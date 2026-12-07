import ExoticS4.Paper.Manifold.CableTaper
import ExoticS4.Paper.Manifold.SeamBarCollars

/-!
# The stationary handle collars and the C end of the cable

In native C coordinates the fiber lies within radius `3/2` of `2`, and the
base lies within radius `1/4` of `1`. The exceptional C axis is outside
every stationary chart. These conditions separate the actual tapered C
attachment from seams 2, 4 and 5 (X l.618–623, 692–715).
-/

open Set Topology

namespace ExoticS4.KnotBar

/-- At an intersection with a stationary chart, a weighted C point is regular
and the native coordinates are exactly those read by the stationary chart. -/
theorem seamSevenWeightedChart_stationary_coordinates
    (U : TopologicalSpace.Opens (ℂ × ℂ))
    (hU : ∀ w f, (f, w) ∈ U → pw (-1) w f = f) {q v : ℂ × ℂ}
    (hq : q ∈ seamSevenWeightedChart.target)
    (hv : v ∈ (stationaryRegionOSpaceChart U hU).target)
    (he : seamSevenWeightedChart.symm q = (stationaryRegionOSpaceChart U hU).symm v) :
    fillInv q = v ∧ v ∈ seamSevenProductChart.target := by
  have h := hq
  rw [seamSevenWeightedChart_target] at h
  have hα : q.1 ≠ 0 := by
    intro hz
    have hf : q ∈ fillSet :=
      ⟨h.1, h.2.2.2.resolve_left (fun hn ↦ hn.1 hz)⟩
    have he' : OpenGlue.inr fillGlue (⟨q, hf⟩ : fillBlock) =
        OpenGlue.inl fillGlue ((stationaryRegionChart U hU).symm v) :=
      (seamSevenWeightedChart_symm_fill ⟨q, hf⟩).symm.trans he
    obtain ⟨hb, hby⟩ := OpenGlue.inr_eq_inl_iff.mp he'
    exact (fillGlue_target_iff ⟨q, hf⟩).mp (hby ▸ fillGlue.map_source hb) hz
  have hβ : q.2 ≠ 0 := h.2.2.2.elim And.right (fun hb ↦ norm_pos_iff.mp
    ((by norm_num : (0 : ℝ) < 1 / 2).trans hb.1))
  have ht := fillInv_mem_seamSevenProductChart_target hq hα hβ
  have heq := stationaryRegionOSpaceChart_symm_inj _ _ _ _ ht hv
    ((seamSevenWeightedChart_symm_regular hq hα hβ).symm.trans he)
  exact ⟨heq, heq ▸ ht⟩

namespace CableBar

open BarPantsCollar

/-- The native C fiber stays bounded while seam 2 is in the outer fiber region. -/
theorem disjoint_taperedRightCollar_seamTwoCollar :
    Disjoint (range taperedRightCollar) (range seamTwoCollar) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨d, hd⟩
  have hm := seamTwoCoord_mem d
  change seamTwoChart.symm (seamTwoParam d) = _ at hd
  rw [seamTwoParam_apply, seamTwoChart_symm_eq_region _ hm] at hd
  have hv := (seamSevenWeightedChart_stationary_coordinates _ _
    (taperedBlock_subset (taperedProduct p)) (mem_region_target_two hm) hd.symm).2
  rw [seamSevenProductChart_target] at hv
  have hsize : ‖(seamTwoCoord d).1 - 2‖ < 3 / 2 := hv.1.2
  have hn := norm_sub_norm_le (seamTwoCoord d).1 (2 : ℂ)
  norm_num at hn
  linarith [seamTwoImage_norm_gt hm]

/-- The base annuli of seam 4 and the C end are disjoint. -/
theorem disjoint_taperedRightCollar_seamFourCollar :
    Disjoint (range taperedRightCollar) (range seamFourCollar) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨d, hd⟩
  have hm := seamFourImage_subset_target (seamFourCoord_mem d)
  change seamFourChart.symm (seamFourParam d) = _ at hd
  rw [seamFourParam_apply] at hd
  have hv := (seamSevenWeightedChart_stationary_coordinates _ _
    (taperedBlock_subset (taperedProduct p)) hm hd.symm).2
  rw [seamSevenProductChart_target] at hv
  rw [seamFourChart_target] at hm
  let w := (seamFourCoord d).2
  have h₀ : ‖w‖ < 1 / 4 := by simpa only [sub_zero] using hm.2.2
  have h₁ : ‖w - 1‖ < 1 / 4 := hv.2.2
  have hn := norm_sub_norm_le (1 : ℂ) w
  rw [norm_one, norm_sub_rev] at hn
  linarith

/-- The C fiber disk lies inside the circle excluded by seam 5. -/
theorem disjoint_taperedRightCollar_seamFiveCollar :
    Disjoint (range taperedRightCollar) (range seamFiveCollar) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨d, hd⟩
  have hm := seamFiveCoord_mem d
  change seamFiveChart.symm (seamFiveParam d) = _ at hd
  rw [seamFiveParam_apply] at hd
  have hv := (seamSevenWeightedChart_stationary_coordinates _ _
    (taperedBlock_subset (taperedProduct p)) (seamFiveImage_subset_target hm) hd.symm).2
  rw [seamSevenProductChart_target] at hv
  have hsize : ‖(seamFiveCoord d).1 - 2‖ < 3 / 2 := hv.1.2
  linarith [hm.2.1]

/-- The full attaching image of handle bar 45 misses the C cable attachment. -/
theorem disjoint_taperedRightCollar_barFortyFive :
    Disjoint (range taperedRightCollar) (range barFortyFiveSeamPair.chart) := by
  have h45 : range barFortyFiveSeamPair.chart = range seamFourCollar ∪ range seamFiveCollar :=
    (Set.Sum.elim_range barFortyFiveFirstCollar seamFiveCollar).trans
      (congrArg (· ∪ range seamFiveCollar) barFortyFiveFirstCollar_range)
  rw [h45]
  exact disjoint_taperedRightCollar_seamFourCollar.union_right
    disjoint_taperedRightCollar_seamFiveCollar

end CableBar
end ExoticS4.KnotBar
