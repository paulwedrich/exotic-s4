import ExoticS4.Paper.Manifold.BarZeroThreeMarking
import ExoticS4.Paper.Manifold.SeamBasing

/-!
# Stationary collars outside the corresponding bar-03 overlaps

The seam-zero fiber stays between the two stationary fiber regions of
bar 12. The two base collars of bar 45 lie inside a bounded base region,
whereas seam three lies in the large A end (X l.618–623, 692–715).
-/

set_option autoImplicit false

open Set Topology

namespace ExoticS4.KnotBar

noncomputable section

open BarPantsCollar BarAttachment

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

private theorem norm_lt_of_seamZero_stationary (U : TopologicalSpace.Opens (ℂ × ℂ))
    (hU : ∀ w f, (f, w) ∈ U → pw (-1) w f = f) {q : ℂ × ℂ}
    (hq : q ∈ (stationaryRegionOSpaceChart U hU).target) (p : Domain)
    (he : seamZeroBarCollar p = (stationaryRegionOSpaceChart U hU).symm q) :
    ‖q.1‖ < 3 / 2 := by
  have hw : (p.2.1 : ℂ) ^ 2 = q.2 := by
    rw [← seamZeroBarCollar_filledBase, he, stationaryBase U hU hq]
  have htarget := hq
  rw [stationaryRegionOSpaceChart_target, stationaryRegionChart_target] at htarget
  obtain ⟨f, hf, hnorm, hsheet⟩ :=
    seamZeroBarCollar_inner_sheet p (hw ▸ htarget.2.2.2)
  rw [hw] at hsheet
  rcases hsheet with ⟨ha, hp⟩ | ⟨hb, hp⟩
  · have hs := stationaryRegionOSpaceChart_symm_ptA (hfix := hU)
      (show q ∈ blockA from ⟨htarget.1, ha⟩) htarget.2.1
    have hh := hp.symm.trans (he.trans hs)
    have h : (f, q.2) = q := by
      have hh' := OpenGlue.inl_injective (e := fillGlue) hh
      rw [ptA_of_mem (show (f, q.2) ∈ blockA from ⟨hf, ha⟩), ptA_of_mem ⟨htarget.1, ha⟩] at hh'
      exact congrArg Subtype.val (OpenGlue.inl_injective hh')
    exact (congrArg Prod.fst h) ▸ hnorm
  · have hs := stationaryRegionOSpaceChart_symm_ptB (hfix := hU)
      (show q ∈ blockB from ⟨htarget.1, hb⟩) htarget.2.1
    have hh := hp.symm.trans (he.trans hs)
    have hh' := OpenGlue.inl_injective (e := fillGlue) hh
    rw [ptB_of_mem (show (f, q.2) ∈ blockB from ⟨hf, hb⟩), ptB_of_mem ⟨htarget.1, hb⟩] at hh'
    have h : (f, q.2) = q := congrArg Subtype.val (OpenGlue.inr_injective hh')
    exact (congrArg Prod.fst h) ▸ hnorm

/-- Seam zero of bar 03 misses both stationary fiber collars of bar 12. -/
theorem disjoint_seamZero_barTwelve :
    Disjoint (range seamZeroBarCollar) barTwelveSeamPair.chart.target := by
  rw [SeamPair.target_eq_range, Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨d | d, hd⟩
  · change seamOneChart.symm (seamOneCoord d) = _ at hd
    have hm := seamOneCoord_mem d
    rw [seamOneChart_symm_eq_region _ hm] at hd
    have hn := norm_lt_of_seamZero_stationary _ _ (mem_region_target_one hm) p hd.symm
    have ht := seamOneImage_subset_target hm
    rw [seamOneChart_target] at ht
    linarith [(seamOneFiber_norms ht.1).1]
  · change seamTwoChart.symm (seamTwoParam d) = _ at hd
    rw [seamTwoParam_apply] at hd
    have hm := seamTwoCoord_mem d
    rw [seamTwoChart_symm_eq_region _ hm] at hd
    have hn := norm_lt_of_seamZero_stationary _ _ (mem_region_target_two hm) p hd.symm
    exact (not_lt_of_ge ((by norm_num : (3 / 2 : ℝ) ≤ 16).trans (seamTwoImage_norm_gt hm).le)) hn

/-- The large A-end seam three misses both stationary base collars of bar 45. -/
theorem disjoint_seamThree_barFortyFive :
    Disjoint (range seamThreeBarCollar) barFortyFiveSeamPair.chart.target := by
  rw [SeamPair.target_eq_range, Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨d | d, hd⟩
  · change seamFourCollar (barFortyFiveReverse d) = _ at hd
    let d' := barFortyFiveReverse d
    change seamFourChart.symm (seamFourParam d') = _ at hd
    rw [seamFourParam_apply] at hd
    have ht := seamFourImage_subset_target (seamFourCoord_mem d')
    have hw := (congrArg filledBase hd).symm.trans (stationaryBase _ _ ht)
    have hn := seamThreeBarCollar_base_bound p
    rw [hw] at hn
    rw [seamFourChart_target] at ht
    exact (not_lt_of_ge ((by norm_num : (1 / 4 : ℝ) ≤ 256).trans hn.le))
      (by simpa only [sub_zero] using ht.2.2)
  · change seamFiveChart.symm (seamFiveParam d) = _ at hd
    rw [seamFiveParam_apply] at hd
    have ht := seamFiveImage_subset_target (seamFiveCoord_mem d)
    have hw := (congrArg filledBase hd).symm.trans (stationaryBase _ _ ht)
    have hn := seamThreeBarCollar_base_bound p
    rw [hw] at hn
    rw [seamFiveChart_target] at ht
    have htri := norm_sub_norm_le (seamFiveCoord d).2 1
    rw [norm_one] at htri
    linarith [ht.2.2]

end

end ExoticS4.KnotBar
