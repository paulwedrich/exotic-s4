import ExoticS4.Paper.Manifold.CableTaper
import ExoticS4.Paper.Manifold.SeamBarCollars

/-!
# Stationary handle collars and the B end of the cable

In the two native bundle blocks the B end of bar 67 has fiber norm less than
`3 / 2`. A stationary collar meeting that end must have the same native fiber
and base coordinates there (X l.500–513, 618–623, 692–715).
-/

set_option autoImplicit false

open Set Topology

namespace ExoticS4.KnotBar

/-- A stationary point in the rotating seam-six chart lies in the native
inner disk over the B annulus (X l.500–513). -/
theorem stationary_mem_seamSixRegion_of_eq
    (U : TopologicalSpace.Opens (ℂ × ℂ)) (hfix : ∀ w f, (f, w) ∈ U → pw (-1) w f = f)
    {p q : ℂ × ℂ} (hp : p ∈ (stationaryRegionOSpaceChart U hfix).target)
    (hq : q ∈ seamSixSet)
    (heq : (stationaryRegionOSpaceChart U hfix).symm p = seamSixChart.symm q) :
    p ∈ seamSixRegion := by
  rw [stationaryRegionOSpaceChart_target, stationaryRegionChart_target] at hp
  have he : (stationaryRegionChart U hfix).symm p = seamSixBundleChart.symm q :=
    OpenGlue.inl_injective heq
  rcases (Set.ext_iff.mp baseA_union_baseB p.2).mpr hp.2.2 with hb | hb
  · rw [stationaryRegionChart_symm_of_mem_baseA U hfix p hp.1 hb hp.2.1] at he
    have hw : p.2 = q.2 := (congrArg BundleSpace.proj he).trans (seamSixBundleChart_symm_proj hq)
    have ht := (seamSixBlockAChart_target q).mpr ⟨hq, hw ▸ hb⟩
    rw [show seamSixBundleChart.symm q =
        OpenGlue.inl bundleGlue (seamSixBlockAChart.symm q) from
      OpenGlue.partialHomeomorph_symm_left _ _ seamSix_agree seamSix_inj ht] at he
    rw [show p = (seamSixBlockAChart.symm q).val from
      congrArg Subtype.val (OpenGlue.inl_injective he)]
    exact (seamSixBlockAChart_source _).mp (seamSixBlockAChart.map_target ht)
  · rw [stationaryRegionChart_symm_of_mem_baseB U hfix p hp.1 hb hp.2.1] at he
    have hw : p.2 = q.2 := (congrArg BundleSpace.proj he).trans (seamSixBundleChart_symm_proj hq)
    have ht := (seamSixBlockBChart_target q).mpr ⟨hq, hw ▸ hb⟩
    rw [show seamSixBundleChart.symm q =
        OpenGlue.inr bundleGlue (seamSixBlockBChart.symm q) from
      OpenGlue.partialHomeomorph_symm_right _ _ seamSix_agree seamSix_inj ht] at he
    rw [show p = (seamSixBlockBChart.symm q).val from
      congrArg Subtype.val (OpenGlue.inr_injective he)]
    exact (seamSixBlockBChart_source _).mp (seamSixBlockBChart.map_target ht)

namespace CableBar

private theorem stationary_notMem_left
    {U : TopologicalSpace.Opens (ℂ × ℂ)} {hfix : ∀ w f, (f, w) ∈ U → pw (-1) w f = f}
    {p : ℂ × ℂ} (hp : p ∈ (stationaryRegionOSpaceChart U hfix).target) (h : p ∉ seamSixRegion) :
    (stationaryRegionOSpaceChart U hfix).symm p ∉ range taperedEndCollars.left := by
  intro hc
  obtain ⟨x, hx⟩ := matchedEndCollars_left_subset hc
  exact h (stationary_mem_seamSixRegion_of_eq U hfix hp (seamSixProduct.symm x).property hx.symm)

/-- Both actual collars of bar 12 miss the B end of the tapered cable,
since their native fibers have norm at least two (X l.618–623, 692–715). -/
theorem disjoint_barTwelve_taperedLeft :
    Disjoint barTwelveSeamPair.chart.target (range taperedEndCollars.left) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨p | p, _, rfl⟩
  · change seamOneChart.symm (seamOneCoord p) ∉ _
    have hp := seamOneCoord_mem p
    rw [seamOneChart_symm_eq_region _ hp]
    apply stationary_notMem_left (mem_region_target_one hp)
    have ht := seamOneImage_subset_target hp
    rw [seamOneChart_target] at ht
    intro hs
    linarith [(seamOneFiber_norms ht.1).1, hs.1]
  · change seamTwoChart.symm (seamTwoParam p) ∉ _
    rw [seamTwoParam_apply]
    have hp := seamTwoCoord_mem p
    rw [seamTwoChart_symm_eq_region _ hp]
    apply stationary_notMem_left (mem_region_target_two hp)
    have ht := seamTwoImage_subset_target hp
    rw [seamTwoChart_target] at ht
    intro hs
    linarith [(seamTwoFiber_norms ht.1).1, hs.1]

/-- At the reversed first collar of bar 45 the native fiber lies outside the
disk of radius two. Its second collar lies over the C annulus (X l.618–623, 692–715). -/
theorem disjoint_barFortyFive_taperedLeft :
    Disjoint barFortyFiveSeamPair.chart.target (range taperedEndCollars.left) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨p | p, _, rfl⟩
  · change seamFourChart.symm (seamFourParam (barFortyFiveReverse p)) ∉ _
    rw [seamFourParam_apply]
    have ht := seamFourImage_subset_target (seamFourCoord_mem (barFortyFiveReverse p))
    apply stationary_notMem_left ht
    rw [seamFourChart_target] at ht
    intro hs
    linarith [ht.1.2, hs.1]
  · change seamFiveChart.symm (seamFiveParam p) ∉ _
    rw [seamFiveParam_apply]
    have ht := seamFiveImage_subset_target (seamFiveCoord_mem p)
    apply stationary_notMem_left ht
    rw [seamFiveChart_target] at ht
    intro hs
    exact (not_lt_of_ge (baseEndAnnulus_one_re ht.2).le) (baseEndAnnulus_zero_re hs.2)

end CableBar
end ExoticS4.KnotBar
