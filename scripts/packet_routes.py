"""Transport the Contour grouping to other prices without sorting twice.

The search tree is only a candidate row function. Its values on all rows
are compared to independent input and batch lists by two kernel checks.
"""

from collections import defaultdict
import re


def table(source, branch, codes, unpack, coefficient):
    old = source / "Contour" / branch / "Rows.lean"
    raw = [int(a) for a in re.findall(r"\b\d{15,}\b", old.read_text())]
    targets = defaultdict(dict)
    for x, y in zip(raw, codes, strict=True):
        assert unpack(x) == unpack(y)
        k = 0
        for a, b in unpack(x):
            k = 2**24 * k + a * 4096 + b
        i = x % 2**64
        assert targets[i].setdefault(k, coefficient(y)) == coefficient(y)

    def tree(key, items):
        if len(items) == 1:
            return str(items[0][1])
        m = len(items) // 2
        a = tree(key, items[:m])
        b = tree(key, items[m:])
        if a == b:
            return a
        return f"(if Nat.ble {key} {items[m - 1][0]} then {a} else {b})"

    lines = [
        "def address (e : Row) : ℕ :=",
        "  e.2.foldl (fun k p => 16777216 * k + p.1 * 4096 + p.2) 0",
        "",
    ]
    leaves = []
    for i, d in sorted(targets.items()):
        if len(set(d.values())) == 1:
            value = str(next(iter(d.values())))
        else:
            name = f"at{i}"
            lines += [
                f"def {name} (k : ℕ) : ℤ :=",
                "  " + tree("k", sorted(d.items())),
                "",
            ]
            value = f"({name} (address e))"
        leaves.append((i, value))

    chunks = []
    for j in range(0, len(leaves), 16):
        part = leaves[j : j + 16]
        v = tree("i", part)
        key = f"piece{j}"
        par = " (e : Row)" if "address e" in v else ""
        decl = f"def {key} (i : ℕ){par} : ℤ :="
        if "Nat.ble" not in v:
            decl = decl.replace("(i :", "(_i :")
        lines += [decl, "  " + v, ""]
        chunks.append((part[-1][0], f"({key} i{' e' if par else ''})"))

    lines += [
        "def convert (e : Row) : ℤ :=",
        "  let i := 2 * e.1.natAbs + (if e.1 < 0 then 1 else 0)",
        "  " + tree("i", chunks),
    ]
    return "\n".join(lines)


def generate(source, branch, codes, unpack, coefficient, loc, emit, blocks, join):
    route = f"Bilayer.Contour.{branch}"
    orig = f"Contour.{branch}"
    emit(
        "Convert",
        ["Bilayer.Contour.Column.Retag", route + ".Rows", loc + ".Rows"],
        table(source, branch, codes, unpack, coefficient),
    )
    before = f"theorem before : eqRows ({orig}.rows.map (adjust convert)) rows = true :="
    after = f"theorem after : same ({orig}.Proofs.batches.map (List.map (adjust convert))) batches = true :="
    # Split along the source concatenations, *before* mapping. This keeps
    # the definitional reduction from retaining the entire mapped list.
    rule = (
        "private theorem chain{0} {{α : Type}} {{A B C D : List α}} {{f : α → α}}\n"
        "    (h : A.map f = B) (k : C.map f = D) : (A ++ C).map f = B ++ D := by\n"
        "  rw [List.map_append,h,k]"
    )
    parts = list(range(0, len(codes), 300))
    bodies = [rule.format("Input")]
    for i in parts:
        bodies.append(
            f"theorem rowPart{i} : {orig}.part{i}.map (adjust convert) = part{i} :=\n"
            "  (eqRows_iff ..).mp (by decide +kernel)"
        )
    proof = f"rowPart{parts[0]}"
    for i in parts[1:]:
        proof = f"(chainInput {proof} rowPart{i})"
    bodies.append(before + "\n  (eqRows_iff ..).mpr\n    " + proof)
    before = "\n\n".join(bodies)

    bodies = [rule.format("Output")]
    for k in blocks:
        bodies.append(
            f"theorem match_{k} : {orig}.Proofs.{k}.map (List.map (adjust convert)) = {k} :=\n"
            "  (same_iff_eq ..).mp (by decide +kernel)"
        )
    proof = join(["match_" + k for k in blocks], lambda a, b: f"(chainOutput {a} {b})")
    bodies.append(after + "\n  (same_iff_eq ..).mpr\n    " + proof)
    after = "\n\n".join(bodies)

    emit("Before", [loc + ".Proofs.Convert"], before)
    emit(
        "After",
        [loc + ".Proofs.Convert", loc + ".Proofs.AllData", route + ".Proofs.AllData"],
        after,
    )
    emit(
        "Wiring",
        [loc + ".Proofs.Before", loc + ".Proofs.After", route + ".Proofs.Wiring"],
        "theorem routed : Packets.Folio.same (Loops.groups (Loops.sortedRows rows)) batches = true :=\n"
        f"  reroute convert {orig}.Proofs.routed before after",
    )
