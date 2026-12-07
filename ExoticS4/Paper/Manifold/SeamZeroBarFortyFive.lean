import ExoticS4.Paper.Manifold.SeamZeroClosed
import ExoticS4.Paper.Manifold.SeamBarCollars

/-!
# Separation of the seam-zero collar from bar 45

The B end lies outside the native seam-zero fiber disk. At the C end the
two normal tapers exclude a common point near the negative sheet (X l.618–623, 692–715).
-/

set_option autoImplicit false

open Set Topology

namespace ExoticS4.KnotBar

open BarPantsCollar BarAttachment

/-- Seam zero misses the two actual stationary collars of bar 45, including
the reversed parametrization of its B end (X l.618–623, 692–715). -/
theorem disjoint_seamZero_barFortyFive :
    Disjoint (range seamZeroBarCollar) barFortyFiveSeamPair.chart.target := by
  rw [SeamPair.target_eq_range, Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨d | d, hd⟩
  · change seamFourChart.symm (seamFourParam (barFortyFiveReverse d)) = _ at hd
    rw [seamFourParam_apply] at hd
    have ht := seamFourImage_subset_target (seamFourCoord_mem (barFortyFiveReverse d))
    have hn := (seamZeroBarCollar_stationary_bounds _ _ ht p hd.symm).1
    rw [seamFourChart_target] at ht
    linarith [ht.1.2]
  · change seamFiveChart.symm (seamFiveParam d) = _ at hd
    rw [seamFiveParam_apply] at hd
    let q := seamFiveCoord d
    have hm : q ∈ seamFiveImage := seamFiveCoord_mem d
    have ht := seamFiveImage_subset_target hm
    have hsheet := (seamZeroBarCollar_stationary_bounds _ _ ht p hd.symm).2
    rw [seamFiveChart_target] at ht
    have h := hsheet ht.2 ht.1.2
    have hb : ‖q.2 - 1‖ < 1 / 4 := ht.2.2
    have hf : ‖q.1 + 1‖ ≤ ‖q.2 - 1‖ := h.trans (by
      nlinarith [mul_nonneg (norm_nonneg (q.2 - 1)) (show 0 ≤ 1 - ‖q.2 - 1‖ by linarith)])
    have hz := norm_outerFiberInv_sub_one_le (f := 2 - q.1) (by rw [norm_sub_rev]; exact ht.1.2)
    rw [show (2 : ℂ) - q.1 - 3 = -(q.1 + 1) by ring, norm_neg] at hz
    change ‖seamFiveFiberInv q.1 - 1‖ ≤ 3 * ‖q.1 + 1‖ at hz
    have hz' : ‖seamFiveFiberInv q.1 - 1‖ ≤ 3 * ‖q.2 - 1‖ := by linarith
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hz' 2
    have hw := hm.2.2.2
    nlinarith [pantsTaper_le_sub_one_sq (seamFiveFiberInv q.1),
      mul_nonneg (norm_nonneg (q.2 - 1)) (show 0 ≤ 1 - ‖q.2 - 1‖ by linarith)]

end ExoticS4.KnotBar
