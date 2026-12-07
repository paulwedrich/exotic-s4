import ExoticS4.Paper.Manifold.CableSeamOneEdge
import ExoticS4.Paper.Manifold.StationaryCableB
import ExoticS4.Paper.Manifold.StationaryCableC
import ExoticS4.Paper.Manifold.ThreeBarHausdorff

/-!
# Closed overlap graphs for the stationary bars and the tapered cable

The B end misses both stationary handle bars. On the C end only seam one
can meet the cable, and its overlap stays in the C end on taking cable-side
limits (X l.618–623, 692–715).
-/

set_option autoImplicit false

open Set Topology

namespace ExoticS4.KnotBar.CableHandleAttachment

open BarPantsCollar CableBar

noncomputable section

local notation "L" => CableBar.taperedEndCollars
local notation "F" => CableBar.attachment L

private theorem rightEnd_subset_target : range rightEnd ⊆ (F).target := by
  rintro _ ⟨p, rfl⟩
  have hm : ((L).right p, rightEnd p) ∈ OpenGlue.graph F := by
    rw [CableBar.attachment_graph]
    exact .inr ⟨p, rfl⟩
  have hmap : F ((L).right p) = rightEnd p := hm.2
  rw [← hmap]
  exact (F).map_source hm.1

/-- All cable-side limits of the overlap with bar 12 are still in the open
attaching target of the cable. -/
theorem tapered_barTwelve_closure_subset :
    closure (F '' (barTwelveSeamPair.chart.target ∩ (F).source)) ⊆ (F).target := by
  have hsub : F '' (barTwelveSeamPair.chart.target ∩ (F).source) ⊆
      rightEnd '' {p | taperedRightCollar p ∈ range seamOneCollar} := by
    rintro _ ⟨x, ⟨hx, hxF⟩, rfl⟩
    have hg : (x, F x) ∈ OpenGlue.graph F := ⟨hxF, rfl⟩
    rw [CableBar.attachment_graph] at hg
    rcases hg with ⟨p, h⟩ | ⟨p, h⟩
    · exact (disjoint_left.mp disjoint_barTwelve_taperedLeft hx ⟨p, congrArg Prod.fst h⟩).elim
    · refine ⟨p, ?_, congrArg Prod.snd h⟩
      have h12 : range barTwelveSeamPair.chart = range seamOneCollar ∪ range seamTwoCollar :=
        Set.Sum.elim_range seamOneCollar seamTwoCollar
      rw [BarAttachment.SeamPair.target_eq_range, h12] at hx
      have hpoint : taperedRightCollar p = x := congrArg Prod.fst h
      rw [← hpoint] at hx
      rcases hx with h₁ | h₂
      · exact h₁
      · exact (disjoint_left.mp disjoint_taperedRightCollar_seamTwoCollar ⟨p, rfl⟩ h₂).elim
  exact (closure_mono hsub).trans (closure_seamOne_rightEnd_subset.trans rightEnd_subset_target)

/-- Both stationary collars of the actual bar 45 miss the cable. -/
theorem disjoint_barFortyFive_taperedCable :
    Disjoint barFortyFiveSeamPair.chart.target (F).source := by
  rw [Set.disjoint_left]
  intro x hx hxF
  have hg : (x, F x) ∈ OpenGlue.graph F := ⟨hxF, rfl⟩
  rw [CableBar.attachment_graph] at hg
  rcases hg with ⟨p, h⟩ | ⟨p, h⟩
  · exact disjoint_left.mp disjoint_barFortyFive_taperedLeft hx ⟨p, congrArg Prod.fst h⟩
  · rw [BarAttachment.SeamPair.target_eq_range] at hx
    exact disjoint_left.mp disjoint_taperedRightCollar_barFortyFive ⟨p, congrArg Prod.fst h⟩ hx

/-- The actual two stationary bars with the tapered cable form a Hausdorff space
whenever the collared three-dimensional handle pieces have closed outward rays. -/
theorem tapered_t2Space_of_closedRays (H K : KnotBarPiece) (a b c d : Fin 2 → ℤ)
    (hH : H.space.IsClosedRays) (hK : K.space.IsClosedRays) :
    T2Space (Space H K a b c d L) := by
  apply tapered_t2Space H K a b c d hH hK tapered_barTwelve_closure_subset
  rw [Set.disjoint_iff_inter_eq_empty.mp disjoint_barFortyFive_taperedCable, image_empty, closure_empty]
  exact empty_subset _

end

end ExoticS4.KnotBar.CableHandleAttachment
