module

public import Bilayer.Stamp.Geometry

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker


open Translation
variable {n m : ℕ} {i j r : Rung n} {M : Finset (Rung n)}
variable {α : Cell → Option (Rung n)} {L K : List ℕ}

structure Charted (n : ℕ) (L K : List ℕ) : Prop where
  left : L.Nodup
  right : K.Nodup
  different : Disjoint L.toFinset K.toFinset
  lo : Covers (plot n) L 0 (ex n)
  hi : Covers (plot n) K (ex n) 0

theorem charted_wide (n : ℕ) :
    Charted n [2017,2082,2080] [2209,2146,2144] := by
  refine ⟨by decide,by decide,by decide,?_,?_⟩
  · intro k h
    obtain ⟨⟨_|_,_|_⟩,_,rfl⟩ := mem_image.mp h
    · intro _
      refine ⟨2017,by decide,?_⟩
      rw [plot_succ]
      change some (wrap n (-(1,0))) = some (0-ex n)
      rw [map_neg,zero_sub]; rfl
    · simp [contact,lattice]
    · intro _
      refine ⟨2080,by decide,?_⟩
      rw [plot_succ]
      change some (wrap n (-(0,1))) = some (0-ey n)
      rw [map_neg,zero_sub]; rfl
    · intro _
      refine ⟨2082,by decide,?_⟩
      rw [plot_succ]
      change some (ey n) = some (0+ey n)
      rw [zero_add]
  · intro k h
    obtain ⟨⟨_|_,_|_⟩,_,rfl⟩ := mem_image.mp h
    · simp [contact,lattice]
    · intro _
      refine ⟨2209,by decide,?_⟩
      rw [plot_succ]
      change some (wrap n ((1,0)+(1,0))) = some (ex n+ex n)
      rw [map_add]; rfl
    · intro _
      refine ⟨2144,by decide,?_⟩
      rw [plot_succ]
      change some (wrap n ((1,0)-(0,1))) = some (ex n-ey n)
      rw [map_sub]; rfl
    · intro _
      refine ⟨2146,by decide,?_⟩
      rw [plot_succ]
      change some (wrap n ((1,0)+(0,1))) = some (ex n+ey n)
      rw [map_add]; rfl

theorem charted_small :
    Charted 1 [2273,2082,2084] [2209,2146,2148] := by
  refine ⟨by decide,by decide,by decide,?_,?_⟩
  · intro k h
    obtain ⟨⟨_|_,_|_⟩,_,rfl⟩ := mem_image.mp h
    · exact fun _ => ⟨2273,by decide,by rw [plot_succ]; decide +kernel⟩
    · simp [contact,lattice]
    · exact fun _ => ⟨2084,by decide,by rw [plot_succ]; decide +kernel⟩
    · exact fun _ => ⟨2082,by decide,by rw [plot_succ]; decide +kernel⟩
  · intro k h
    obtain ⟨⟨_|_,_|_⟩,_,rfl⟩ := mem_image.mp h
    · simp [contact,lattice]
    · exact fun _ => ⟨2209,by decide,by rw [plot_succ]; decide +kernel⟩
    · exact fun _ => ⟨2148,by decide,by rw [plot_succ]; decide +kernel⟩
    · exact fun _ => ⟨2146,by decide,by rw [plot_succ]; decide +kernel⟩
end Bilayer.Triplet.Cluster.Stamp
