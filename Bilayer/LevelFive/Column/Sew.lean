module

public import Bilayer.Contour.Column.Renew
public import Bilayer.LevelFive.Column.Ends
public import Bilayer.LevelFive.Forward.All
public import Bilayer.LevelFive.Reverse.All
public import Bilayer.Seventh.Ends.PrefixPositive
public import Bilayer.Seventh.Ends.PrefixNegative
public import Bilayer.Seventh.Forward.LongPosStart
public import Bilayer.Seventh.Reverse.LongNegStart

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp.LevelFive
open Long (pos' neg' lo hi)

theorem good_pos : Packets.Verified measure pos' lo hi 5 tailCap coupon :=
  Packets.renew (by decide) Long.pos_prefix Long.pos0 pos6 (fun _ => Forward.complete)

theorem good_neg : Packets.Verified measure neg' hi lo 5 tailCap coupon :=
  Packets.renew (by decide) Long.neg_prefix Long.neg0 neg6 (fun _ => Reverse.complete)

end Bilayer.Triplet.Cluster.Stamp.LevelFive
