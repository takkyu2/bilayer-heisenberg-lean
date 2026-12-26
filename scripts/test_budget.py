"""Unit checks for the bilayer job ledger. No Lean or external workload."""
import unittest

from scripts.budget import allowed, descendants, usage, replace_paused


class LedgerTest(unittest.TestCase):
    def test_cutoffs(self):
        self.assertTrue(allowed((3, 140, 100, 2.5)))
        for row in [(4, 70, 104, 0), (1, 140.01, 122, 2),
                    (1, 91, 99.8, 1), (0, 20, 175, 3)]:
            self.assertFalse(allowed(row))

    def test_staged_admission(self):
        jobs = {"local": dict(roots=[[1, 10]], peak=57, slots=1),
                "slab": dict(roots=[[2, 20]], peak=34, slots=1),
                "crest": dict(roots=[[3, 30]], peak=1, slots=0),
                "rows": dict(roots=[[4, 40]], peak=14, slots=0),
                "whole": dict(roots=[[5, 50]], peak=16, slots=1)}
        snap = ({i: i*10 for i in range(1, 6)}, {6: 4},
                {1: 20, 2: 9, 3: 0.5, 4: 1, 5: 0.5, 6: 3}, 210)
        self.assertEqual(usage(jobs, snap, False), (3, 122, 122, 0))
        self.assertTrue(allowed(usage(jobs, snap, False)))
        replace_paused(jobs, snap, "crest", 3, 74, 1, lambda p: True)
        self.assertFalse(allowed(usage(jobs, snap, False)))
        snap[0].pop(1)
        snap[2].pop(1)
        self.assertFalse(allowed(usage(jobs, snap, False)))
        self.assertEqual(usage(jobs, snap[:3]+(230,), False), (3, 138, 106, 0))
        self.assertTrue(allowed(usage(jobs, snap[:3]+(230,), False)))

    def test_descendants_and_reuse(self):
        parents = {8: 6, 3: 8, 9: 4}
        self.assertEqual(descendants({6}, parents), {3, 6, 8})
        jobs = {"one": dict(roots=[[6, 2]], peak=47, slots=1),
                "old": dict(roots=[[9, 1]], peak=53, slots=2)}
        snap = ({6: 2, 9: 9}, parents, {6: 1, 3: 20, 8: 3, 9: 2}, 146)
        self.assertEqual(usage(jobs, snap, False), (1, 49, 123, 2))
        self.assertEqual(list(jobs), ["one"])

    def test_paused_dispatcher(self):
        jobs = {"one": dict(roots=[[6, 2]], peak=47, slots=1)}
        snap = ({6: 2}, {}, {6: 0.5}, 174)
        bad = [({6: 3}, {}, {6: 0.5}, 174),
               ({6: 2}, {}, {6: 1.5}, 174),
               ({6: 2, 8: 8}, {8: 6}, {6: 0.5, 8: 0.1}, 174)]
        for s in bad:
            with self.assertRaises(ValueError):
                replace_paused(jobs, s, "one", 6, 1, 0, lambda p: True)
        with self.assertRaises(ValueError):
            replace_paused(jobs, snap, "one", 6, 1, 0, lambda p: False)
        self.assertEqual(jobs["one"]["peak"], 47)
        replace_paused(jobs, snap, "one", 6, 1, 0, lambda p: True)
        self.assertEqual(usage(jobs, snap, False), (0, 1, 173.5, 0))
        replace_paused(jobs, snap, "one", 6, 80, 1, lambda p: True)
        self.assertFalse(allowed(usage(jobs, snap, False)))

    def test_overrun_and_overlap(self):
        jobs = {"one": dict(roots=[[6, 2]], peak=15, slots=1)}
        snap = ({6: 2, 8: 7}, {8: 6}, {6: 1, 8: 20}, 146)
        self.assertEqual(usage(jobs, snap, False), (1, 21, 146, 0))
        jobs["two"] = dict(roots=[[8, 7]], peak=9, slots=0)
        with self.assertRaises(ValueError):
            usage(jobs, snap, False)


if __name__ == "__main__":
    unittest.main()
