"""Generate higher spatial degree price proposals. All bounds are rechecked in Lean."""

import argparse
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from scripts import (
    angular as ang,
    station as st,
    moments as mo,
    quintic as qt,
    dual as dl,
)
from scripts.reach_rows import paths


def find(j, n=14, degree=10, order=28, samples=459, patch=None, sharp=False, second=-1):
    # Only the worker modifies the rounding scale. The final Lean inequalities
    # use the integer polynomials as written, with no implicit scale.
    dl.R = ang.R = st.R = qt.R = 96 * 2**43
    mo.radial_pts = paths
    p = ang.model(
        j, n=n, orders=(2, second, degree - 2), third=degree, patch=patch, sharp=sharp
    )
    for size in [samples, samples + 133, samples + 240]:
        t = ang.solve(p, n=order, points=size)
        if t is not None:
            break
    if t is None:
        raise ArithmeticError(j)
    for eps in [3e-6, 7e-6, 1.2e-5, 2e-5, 4e-5, 8e-5, 1.6e-4]:
        try:
            A = ang.certified(t, eps)
            if patch is not None:
                patch.finish(p, A)
            v = qt.cover(A, A, trial=st.trial(j), degree=4, verbose=False)
            print(
                "candidate",
                j,
                "degree",
                degree,
                "size",
                size,
                "slack",
                eps,
                "floor",
                v,
                flush=True,
            )
            return A
        except ArithmeticError as e:
            print("retry", j, eps, str(e)[:72], flush=True)
    raise ArithmeticError(j)


def generate(A):
    return (
        ang.generate(A)
        .replace("Bilayer.Angular.", "Bilayer.Reach.")
        .replace("scripts/angular.py", "scripts/reach.py")
        .replace("combine basic additional", "Angular.combine basic additional")
        .replace(
            "open Bilayer.Dynamic Block Signal Quintic Wide",
            "open Bilayer.Dynamic Block Signal Quintic Wide\nopen Angular (Shift lifted endpoint)",
        )
        .replace(
            "set_option maxHeartbeats 100000000", "set_option maxHeartbeats 240000000"
        )
    )


def field_trial(_):
    return 66877850, 5754500


def run(entry):
    j, field, ladder, refined, kind, *flags = entry
    sharp = bool(flags and flags[0])
    signed = len(flags) > 1 and flags[1]
    family = len(flags) > 2 and flags[2]
    shape = flags[3] if len(flags) > 3 else None
    second = flags[4] if len(flags) > 4 else -1
    if field:
        st.trial = field_trial
    if ladder:
        st.trial = lambda _: tuple(ladder)
    patch = None
    if kind:
        if shape:
            from scripts import triad as twelve_sdp
        elif family:
            from scripts import family as twelve_sdp
        elif signed:
            from scripts import flips as twelve_sdp
        else:
            from scripts import twelve_sdp
        patch = (
            twelve_sdp.Patch(kind == "slab", shape)
            if shape
            else twelve_sdp.Patch(kind == "slab")
        )
    opts = dict(n=16, order=32, samples=601) if refined else {}
    if refined == "prime":
        opts = dict(n=18, degree=11, order=35, samples=710)
    a = find(j, patch=patch, sharp=sharp, second=second, **opts)
    s = generate(a)
    if field:
        s = (
            s.replace("Bilayer.Reach.W", "Bilayer.Field.W")
            .replace("open Angular", "open Bilayer.Reach\nopen Angular")
            .replace("scripts/reach.py.", "scripts/reach.py --field.")
        )
    if ladder:
        s = (
            s.replace("Bilayer.Reach.W", "Bilayer.Ladder.W")
            .replace("open Angular", "open Bilayer.Reach\nopen Angular")
            .replace(
                "scripts/reach.py.",
                f"scripts/reach.py --ladder {ladder[0]} {ladder[1]}.",
            )
        )
    if refined == "prime":
        s = s.replace("scripts/reach.py", "scripts/reach.py --prime")
    elif refined:
        s = s.replace("scripts/reach.py", "scripts/reach.py --refined")
    if kind:
        dest = "Field" if field else "Ladder" if ladder else "Reach"
        s = twelve_sdp.extend(a, s)
        s = s.replace(f"Bilayer.{dest}.W", f"Bilayer.Twelve.{kind.capitalize()}W")
        if dest == "Reach":
            s = s.replace("open Angular", "open Bilayer.Reach\nopen Angular")
        s = s.replace("scripts/reach.py", f"scripts/reach.py --patch {kind}")
    if sharp:
        s = (
            s.replace(
                "public import Bilayer.Reach.Criterion",
                "public import Bilayer.Angular.Sharp.Criterion",
            )
            .replace("exact accepted", "exact Reach.sharp")
            .replace("scripts/reach.py", "scripts/reach.py --sharp")
        )
    if signed:
        s = s.replace(
            "Bilayer.Twelve." + kind.capitalize() + "W",
            "Bilayer.Flips." + kind.capitalize() + "W",
        )
        s = s.replace("scripts/reach.py", "scripts/reach.py --flips")
    if family:
        s = s.replace(
            "Bilayer.Flips." + kind.capitalize() + "W",
            "Bilayer.Family." + kind.capitalize() + "W",
        )
        s = s.replace("scripts/reach.py", "scripts/reach.py --family")
    if shape:
        s = s.replace(
            "Bilayer.Family." + kind.capitalize() + "W",
            "Bilayer.Triad." + kind.capitalize() + "W",
        )
        s = s.replace(
            "scripts/reach.py", "scripts/reach.py --triad " + " ".join(map(str, shape))
        )
    if second >= 0:
        s = s.replace("scripts/reach.py", f"scripts/reach.py --second {second}")
    return a, s


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("nodes", type=int, nargs="+")
    parser.add_argument("--second", type=int, choices=(-1,0,1,2), default=-1,
                        help="angular degree of the second moment; -1 omits that weight")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--out", type=Path)
    trial = parser.add_mutually_exclusive_group()
    trial.add_argument("--field", action="store_true")
    trial.add_argument(
        "--ladder",
        type=int,
        nargs=2,
        metavar=("E", "T"),
        help="use the two integer coefficients printed by scripts.ladder --values",
    )
    preset = parser.add_mutually_exclusive_group()
    preset.add_argument(
        "--prime",
        dest="refined",
        action="store_const",
        const="prime",
        help="use degree 11, 18 nodes, order 35 and 710 samples",
    )
    preset.add_argument(
        "--refined",
        action="store_true",
        help="use 16 quadrature nodes, order 32 and 601 initial samples",
    )
    parser.add_argument(
        "--sharp",
        action="store_true",
        help="test the exact angular endpoints on each momentum half",
    )
    parser.add_argument("--patch", choices=["slab", "flat"])
    parser.add_argument(
        "--flips",
        action="store_true",
        help="add the ground-state Marshall inequalities",
    )
    parser.add_argument(
        "--family",
        action="store_true",
        help="include additional current stationarity rows",
    )
    parser.add_argument(
        "--triad",
        type=int,
        nargs=3,
        metavar=("R", "T", "W"),
        help="include centred three-spin Gram matrix, with radii R,T and bond range W",
    )
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if args.triad and not args.family:
        parser.error("--triad needs --family")
    if args.family and not args.flips:
        parser.error("--family needs --flips")
    if args.flips and not (args.patch and args.sharp):
        parser.error("--flips needs --patch and --sharp")
    if args.field:
        st.trial = field_trial
    if args.ladder:
        st.trial = lambda _: tuple(args.ladder)
    if args.out is None:
        folder = "Ladder" if args.ladder else "Field" if args.field else "Reach"
        args.out = Path("Bilayer") / (
            "Triad"
            if args.triad
            else (
                "Family"
                if args.family
                else "Flips" if args.flips else "Twelve" if args.patch else folder
            )
        )
    if args.write:
        args.out.mkdir(parents=True, exist_ok=True)
    dl.R = 96 * 2**43
    prev = None
    with ProcessPoolExecutor(max_workers=args.jobs) as executor:
        tasks = (
            (
                j,
                args.field,
                args.ladder,
                args.refined,
                args.patch,
                args.sharp,
                args.flips,
                args.family,
                args.triad,
                args.second,
            )
            for j in args.nodes
        )
        for a, s in executor.map(run, tasks):
            j = a.ref
            if prev and prev.ref < j and st.trial(prev.ref) == st.trial(j):
                print(
                    "interval",
                    prev.ref,
                    j,
                    qt.cover(prev, a, trial=st.trial(j), degree=4, verbose=False),
                    flush=True,
                )
            prefix = args.patch.capitalize() if args.patch else ""
            path = args.out / f"{prefix}W{j}.lean"
            if args.write:
                path.write_text(s)
            if path.read_text() != s:
                raise ValueError(path)
            print("matched", path, flush=True)
            prev = a


if __name__ == "__main__":
    main()
