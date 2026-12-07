import ExoticS4.Paper.Manifold.CableTaperHausdorff
import ExoticS4.Paper.Manifold.SeamBarCollars

/-!
# The cable edge along seam one

The C-side cable orbit coordinate is the original stationary fiber coordinate
minus one. On seam one it tends to the deleted orbit of the cable as the base
approaches the inner edge. Thus cable-side limits of this overlap stay in the
open cable end (X l.618–623, 692–715).
-/

set_option autoImplicit false

open Set Filter Topology

namespace ExoticS4.KnotBar.CableBar

noncomputable section

open BarPantsCollar

private theorem stationaryBase (U : TopologicalSpace.Opens (ℂ × ℂ))
    (hU : ∀ w f, (f, w) ∈ U → pw (-1) w f = f) {q : ℂ × ℂ}
    (hq : q ∈ (stationaryRegionOSpaceChart U hU).target) :
    filledBase ((stationaryRegionOSpaceChart U hU).symm q) = q.2 := by
  rw [stationaryRegionOSpaceChart_target, stationaryRegionChart_target] at hq
  change BundleSpace.proj ((stationaryRegionChart U hU).symm q) = _
  rcases (Set.ext_iff.mp baseA_union_baseB q.2).mpr hq.2.2 with hA | hB
  · rw [stationaryRegionChart_symm_of_mem_baseA U hU q hq.1 hA hq.2.1]
    rfl
  · rw [stationaryRegionChart_symm_of_mem_baseB U hU q hq.1 hB hq.2.1]
    rfl

/-- On the overlap with seam one, the normalized orbit differs from its missing
value 2 by at most the square of the original base distance to 1, divided by 16. -/
theorem taperedRightCollar_seamOne_orbit_bound (p : Section × Band) (d : Domain)
    (h : taperedRightCollar p = seamOneCollar d) :
    ‖sectionOrbit p.1.val - 2‖ ≤ ‖filledBase (taperedRightCollar p) - 1‖ ^ 2 / 16 := by
  let q := (taperedProduct p).val
  have htarget := taperedBlock_subset (taperedProduct p)
  have hright : filledBase (taperedRightCollar p) = 1 + q.1 := taperedRightCollar_base p
  have hmem := seamOneCoord_mem d
  have hstat := seamOneChart_symm_eq_region _ hmem
  change taperedRightCollar p = seamOneChart.symm (seamOneCoord d) at h
  rw [hstat] at h
  have h₀ : q.1 ≠ 0 := by
    intro hz
    have hc := (congrArg filledBase h).trans (stationaryBase _ _ (mem_region_target_one hmem))
    rw [hright, hz, add_zero] at hc
    exact hmem.1.2 hc.symm
  have hβ : q.2 ≠ 0 := by
    have hq := htarget
    rw [seamSevenWeightedChart_target] at hq
    exact hq.2.2.2.elim And.right (fun hb ↦ norm_pos_iff.mp
      ((by norm_num : (0 : ℝ) < 1 / 2).trans hb.1))
  have he : fillInv q = seamOneCoord d := by
    change seamSevenWeightedChart.symm q = _ at h
    rw [seamSevenWeightedChart_symm_regular htarget h₀ hβ] at h
    have hseven : fillInv q ∈ seamSevenProductChart.target := by
      rw [seamSevenWeightedChart_target] at htarget
      rw [seamSevenProductChart_target]
      have hsize : ‖(fillInv q).1 - 2‖ < 3 / 2 := by
        convert htarget.2.1 using 1
        congr 1
        change 1 + q.1 ^ 2 * q.2 - 2 = q.1 ^ 2 * q.2 - 1
        ring
      refine ⟨⟨?_, hsize⟩, ?_⟩
      · simp only [punctures, mem_insert_iff, mem_singleton_iff, fillInv]
        rintro (hbad | hbad | hbad)
        · have ho : seamSevenOrbitValue q - 1 = -3 := by
            unfold seamSevenOrbitValue
            linear_combination hbad
          have hs := htarget.2.1
          change ‖seamSevenOrbitValue q - 1‖ < 3 / 2 at hs
          rw [ho, norm_neg] at hs
          norm_num at hs
        · exact (mul_ne_zero (pow_ne_zero 2 h₀) hβ) (by linear_combination hbad)
        · exact htarget.2.2.1 (by unfold seamSevenOrbitValue; linear_combination hbad)
      · change 0 < ‖(1 + q.1) - 1‖ ∧ ‖(1 + q.1) - 1‖ < 1 / 4
        simpa only [add_sub_cancel_left] using ⟨norm_pos_iff.mpr h₀, htarget.1⟩
    exact stationaryRegionOSpaceChart_symm_inj _ _ _ _
      hseven (mem_region_target_one hmem) h
  have hfst : sectionOrbit p.1.val - 2 = (seamOneCoord d).1 - 3 := by
    rw [← taperedProduct_orbit p, ← he]
    change q.1 ^ 2 * q.2 - 2 = 1 + q.1 ^ 2 * q.2 - 3
    ring
  have hsnd : filledBase (taperedRightCollar p) = (seamOneCoord d).2 :=
    hright.trans (congrArg Prod.snd he)
  rw [hfst, hsnd]
  exact hmem.2.2.le.trans (by
    linarith [pantsTaper_le_sub_one_sq (seamOneCoord d).2])

/-- Every cable-side accumulation point of the C overlap with seam one
is still in the open C end of the cable. -/
theorem closure_seamOne_rightEnd_subset :
    closure (rightEnd '' {p | taperedRightCollar p ∈ range seamOneCollar}) ⊆ range rightEnd := by
  let height (p : Cylinder) := p.2.val
  let orbit (p : Cylinder) := sectionOrbit p.1.val
  have hh : Continuous height := continuous_subtypeVal.comp continuous_snd
  have ho : Continuous orbit := continuous_sectionOrbit.comp (continuous_subtypeVal.comp continuous_fst)
  intro p hp
  have hlo : 1 / 2 ≤ height p :=
    (isClosed_le continuous_const hh).closure_subset ((closure_mono (by
      rintro _ ⟨a, _, rfl⟩
      exact a.2.property.1.le)) hp)
  have hhigh : height p < 2 := p.2.property.2
  have hnot : height p ≠ 1 / 2 := by
    intro hp₀
    have hb : (2 - height p) * (16 * ‖orbit p - 2‖) ^ 2 / 2 ≤ height p - 1 / 2 := by
      have hcont : Continuous fun u : Cylinder ↦
          (2 - height u) * (16 * ‖orbit u - 2‖) ^ 2 / 2 :=
        ((continuous_const.sub hh).mul ((continuous_const.mul
          (ho.sub continuous_const).norm).pow 2)).div_const 2
      apply (isClosed_le hcont (hh.sub continuous_const)).closure_subset ((closure_mono ?_) hp)
      rintro _ ⟨a, ⟨d, hd⟩, rfl⟩
      have hb := taperedRightCollar_seamOne_orbit_bound a d hd.symm
      have hn : 16 * ‖sectionOrbit a.1.val - 2‖ ≤ ‖filledBase (taperedRightCollar a) - 1‖ ^ 2 := by
        linarith
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 16 * ‖sectionOrbit a.1.val - 2‖) hn 2
      rw [← pow_mul] at hsq
      norm_num at hsq
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq
        (sub_nonneg.mpr a.2.property.2.le)) (by norm_num)).trans (taperedRightCollar_edge_estimate a)
    have hpos : 0 < (16 * ‖orbit p - 2‖) ^ 2 := by
      have hne : orbit p ≠ 2 := p.1.property.2
      exact pow_pos (mul_pos (by norm_num) (norm_pos_iff.mpr (sub_ne_zero.mpr hne))) _
    rw [hp₀] at hb
    linarith
  exact ⟨(p.1, ⟨height p, lt_of_le_of_ne hlo (Ne.symm hnot), hhigh⟩), rfl⟩

end

end ExoticS4.KnotBar.CableBar
