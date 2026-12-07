/-
One weighted chart for the C rotating disk and the exceptional filling.
-/
module

public import ExoticS4.Paper.Manifold.SeamSevenSections

/-!
# The filled cable seam in the actual corner coordinates

The rotating disk already has stationary bundle coordinates `(f,w)`. Over its
whole C end the change `(f,w) ↦ (w-1,(f-1)/(w-1)²)` is defined; on the overlap
with the filling it is exactly the attaching map. This gives one smooth chart
in `OSpace`, with orbit coordinate `α²β=f-1` (X l.505–523, 540–543).
-/

public section

open Set Topology
open scoped ContDiff Manifold

namespace ExoticS4.KnotBar

/-- The underlying corner gluing uses the `OSpace` atlas. -/
noncomputable local instance seamSevenFillingChartedSpace :
    ChartedSpace (ℂ × ℂ) (OpenGlue fillGlue) :=
  inferInstanceAs (ChartedSpace (ℂ × ℂ) OSpace)

/-- The underlying corner gluing has the `OSpace` smooth structure. -/
local instance seamSevenFillingIsManifold : IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ (OpenGlue fillGlue) :=
  inferInstanceAs (IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ OSpace)

private noncomputable def fullCornerChange : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) where
  toFun := fillMap
  invFun := fillInv
  source := {p | p.2 ≠ 1}
  target := {q | q.1 ≠ 0}
  map_source' _ hp := sub_ne_zero.mpr hp
  map_target' q hq := by simpa [fillInv] using hq
  left_inv' _ hp := fillInv_fillMap hp
  right_inv' _ hq := fillMap_fillInv hq
  open_source := isOpen_ne_fun continuous_snd continuous_const
  open_target := isOpen_ne_fun continuous_fst continuous_const
  continuousOn_toFun := contDiffOn_fillMap.continuousOn
  continuousOn_invFun := contDiff_fillInv.continuous.continuousOn

private noncomputable def seamSevenBeforeFill : OpenPartialHomeomorph BundleSpace (ℂ × ℂ) :=
  stationaryRegionChart seamSevenRegion seamSevenRegion_fixed

private noncomputable def seamSevenWeightedUnfilled : OpenPartialHomeomorph BundleSpace (ℂ × ℂ) :=
  seamSevenBeforeFill.trans fullCornerChange

private noncomputable def seamSevenWeightedFill : OpenPartialHomeomorph fillBlock (ℂ × ℂ) :=
  fillBlock.openPartialHomeomorphSubtypeCoe inferInstance

/-- The orbit-base coordinate in the filled cable seam (X l.514–519). -/
@[expose] def seamSevenOrbitValue (q : ℂ × ℂ) : ℂ := q.1 ^ 2 * q.2

private theorem seamSevenBeforeFill_target :
    seamSevenBeforeFill.target = seamSevenProductChart.target := by
  rw [seamSevenBeforeFill, seamSevenProductChart, stationaryRegionOSpaceChart_target]

private theorem seamSevenWeightedUnfilled_target : seamSevenWeightedUnfilled.target =
    {q | q.1 ≠ 0 ∧ ‖q.1‖ < 1 / 4 ∧ ‖seamSevenOrbitValue q - 1‖ < 3 / 2 ∧
      q.2 ≠ 0 ∧ seamSevenOrbitValue q ≠ 2} := by
  rw [seamSevenWeightedUnfilled, OpenPartialHomeomorph.trans_target, seamSevenBeforeFill_target,
    seamSevenProductChart_target]
  ext q
  change (q.1 ≠ 0 ∧ ((fillInv q).1 ∉ punctures ∧ ‖(fillInv q).1 - 2‖ < 3 / 2) ∧
    (fillInv q).2 ∈ baseEndAnnulus 1) ↔ _
  have hnorm : ‖(fillInv q).1 - 2‖ = ‖seamSevenOrbitValue q - 1‖ := by
    unfold fillInv seamSevenOrbitValue
    congr 1
    ring
  have hbase : (fillInv q).2 ∈ baseEndAnnulus 1 ↔ q.1 ≠ 0 ∧ ‖q.1‖ < 1 / 4 := by
    simp [fillInv, baseEndAnnulus, norm_pos_iff]
  rw [hnorm, hbase]
  constructor
  · rintro ⟨hα, ⟨hpun, hsize⟩, -, hαr⟩
    refine ⟨hα, hαr, hsize, ?_, ?_⟩
    · intro hβ
      apply hpun
      simp [fillInv, hβ, punctures]
    · intro hz
      apply hpun
      rw [fillInv, ← show seamSevenOrbitValue q = q.1 ^ 2 * q.2 from rfl, hz]
      norm_num [punctures]
  · rintro ⟨hα, hαr, hsize, hβ, hz⟩
    refine ⟨hα, ⟨?_, hsize⟩, hα, hαr⟩
    simp only [punctures, mem_insert_iff, mem_singleton_iff, fillInv]
    rintro (h | h | h)
    · have ho : seamSevenOrbitValue q - 1 = -3 := by
        unfold seamSevenOrbitValue
        linear_combination h
      rw [ho, norm_neg] at hsize
      norm_num at hsize
    · have ho : q.1 ^ 2 * q.2 = 0 := by linear_combination h
      exact (mul_ne_zero (pow_ne_zero 2 hα) hβ) ho
    · exact hz (show q.1 ^ 2 * q.2 = 2 by linear_combination h)

private theorem seamSevenWeightedFill_target : seamSevenWeightedFill.target = fillSet :=
  fillBlock.openPartialHomeomorphSubtypeCoe_target inferInstance

private theorem seamSevenWeightedGlue_symm (y : fillBlock) (hy : y ∈ fillGlue.target) :
    y.val ∈ seamSevenWeightedUnfilled.target ∧
      seamSevenWeightedUnfilled.symm y.val = fillGlue.symm y := by
  have hα := (fillGlue_target_iff y).1 hy
  have hx : fillInv y ∈ seamSevenBeforeFill.target := by
    rw [seamSevenBeforeFill_target, seamSevenProductChart_target]
    exact ⟨⟨fillInv_notMem_punctures y hα, (fillInv_mem_seamSevenRegion y hα).1⟩,
      fillInv_mem_C y hα⟩
  exact ⟨⟨hα, hx⟩, (fillGlue_symm_eq_seamSeven y hα).symm⟩

private theorem seamSevenWeighted_agree (x : BundleSpace) (hx : x ∈ fillGlue.source)
    (_hU : x ∈ seamSevenWeightedUnfilled.source) (_hF : fillGlue x ∈ seamSevenWeightedFill.source) :
    seamSevenWeightedUnfilled x = seamSevenWeightedFill (fillGlue x) := by
  let y := fillGlue x
  have h := seamSevenWeightedGlue_symm y (fillGlue.map_source hx)
  change seamSevenWeightedUnfilled x = y.val
  rw [← fillGlue.left_inv hx, ← h.2, seamSevenWeightedUnfilled.right_inv h.1]

private theorem seamSevenWeighted_inj (x : BundleSpace) (hx : x ∈ seamSevenWeightedUnfilled.source)
    (y : fillBlock) (_hy : y ∈ seamSevenWeightedFill.source)
    (h : seamSevenWeightedUnfilled x = seamSevenWeightedFill y) :
    x ∈ fillGlue.source ∧ fillGlue x = y := by
  have hy : y ∈ fillGlue.target := by
    apply (fillGlue_target_iff y).2
    change seamSevenWeightedUnfilled x = y.val at h
    have hq := seamSevenWeightedUnfilled.map_source hx
    rw [h, seamSevenWeightedUnfilled_target] at hq
    exact hq.1
  have hm := (seamSevenWeightedGlue_symm y hy).2
  change seamSevenWeightedUnfilled x = y.val at h
  rw [← h, seamSevenWeightedUnfilled.left_inv hx] at hm
  exact ⟨hm ▸ fillGlue.map_target hy, hm ▸ fillGlue.right_inv hy⟩

/-- One smooth weighted chart across the actual C-end corner (X l.514–523). -/
noncomputable def seamSevenWeightedChart : OpenPartialHomeomorph OSpace (ℂ × ℂ) :=
  OpenGlue.partialHomeomorph seamSevenWeightedUnfilled seamSevenWeightedFill
    seamSevenWeighted_agree seamSevenWeighted_inj

private theorem seamSevenBeforeFill_symm_proj {q : ℂ × ℂ} (hf : q.1 ∉ punctures)
    (hq : q ∈ seamSevenRegion) : BundleSpace.proj (seamSevenBeforeFill.symm q) = q.2 := by
  rcases (Set.ext_iff.mp baseA_union_baseB q.2).mpr
    (baseEndAnnulus_one_avoids hq.2) with hA | hB
  · rw [seamSevenBeforeFill, stationaryRegionChart_symm_of_mem_baseA _ _ q hf hA hq]
    rfl
  · rw [seamSevenBeforeFill, stationaryRegionChart_symm_of_mem_baseB _ _ q hf hB hq]
    rfl

/-- Every point of the weighted C chart on the original bundle side projects
to the C annulus, including on its overlap with the corner filling. -/
theorem seamSevenWeightedChart_inl_base {x : BundleSpace}
    (hx : OpenGlue.inl fillGlue x ∈ seamSevenWeightedChart.source) :
    BundleSpace.proj x ∈ baseEndAnnulus 1 := by
  rw [seamSevenWeightedChart, OpenGlue.partialHomeomorph_source] at hx
  rcases hx with ⟨y, hy, he⟩ | ⟨y, _, he⟩
  · have hxy := (OpenGlue.inl_eq_inl_iff.mp he).symm
    subst y
    have ht : seamSevenBeforeFill x ∈ seamSevenBeforeFill.target :=
      seamSevenBeforeFill.map_source hy.1
    have hq := ht
    rw [seamSevenBeforeFill_target, seamSevenProductChart_target] at hq
    rw [← seamSevenBeforeFill.left_inv hy.1, seamSevenBeforeFill_symm_proj hq.1.1
      ⟨hq.1.2, hq.2⟩]
    exact hq.2
  · obtain ⟨hy, hxy⟩ := OpenGlue.inr_eq_inl_iff.mp he
    have hα := (fillGlue_target_iff y).mp (hxy ▸ fillGlue.map_source hy)
    have he' : x = fillGlue.symm y :=
      (fillGlue.left_inv hy).symm.trans (congrArg fillGlue.symm hxy)
    rw [he', fillGlue_symm_eq_seamSeven y hα]
    change BundleSpace.proj (seamSevenBeforeFill.symm (fillInv y)) ∈ baseEndAnnulus 1
    rw [seamSevenBeforeFill_symm_proj (fillInv_notMem_punctures y hα)
      (fillInv_mem_seamSevenRegion y hα)]
    exact fillInv_mem_C y hα

/-- The exact weighted chart range before choosing an annular thickness for the collar. -/
theorem seamSevenWeightedChart_target : seamSevenWeightedChart.target =
    {q | ‖q.1‖ < 1 / 4 ∧ ‖seamSevenOrbitValue q - 1‖ < 3 / 2 ∧ seamSevenOrbitValue q ≠ 2 ∧
      (q.1 ≠ 0 ∧ q.2 ≠ 0 ∨ 1 / 2 < ‖q.2‖ ∧ ‖q.2‖ < 2)} := by
  rw [seamSevenWeightedChart, OpenGlue.partialHomeomorph_target,
    seamSevenWeightedUnfilled_target, seamSevenWeightedFill_target]
  ext q
  simp only [mem_union, mem_ofPred_eq]
  constructor
  · rintro (h | h)
    · exact ⟨h.2.1, h.2.2.1, h.2.2.2.2, .inl ⟨h.1, h.2.2.2.1⟩⟩
    · refine ⟨h.1, ?_, ?_, .inr h.2⟩
      · have hn : ‖seamSevenOrbitValue q‖ < 1 / 8 := by
          have hα : ‖q.1‖ < 1 / 4 := h.1
          rw [seamSevenOrbitValue, norm_mul, norm_pow]
          nlinarith [norm_nonneg q.1, norm_nonneg q.2, h.2.2]
        have hm := norm_sub_le (seamSevenOrbitValue q) 1
        simp only [norm_one] at hm
        linarith
      · intro hz
        have hn : ‖q.1‖ < 1 / 4 := h.1
        have he := congrArg norm hz
        rw [seamSevenOrbitValue, norm_mul, norm_pow] at he
        norm_num at he
        nlinarith [norm_nonneg q.1, norm_nonneg q.2, h.2.2]
  · rintro ⟨hα, hsize, hz, h | h⟩
    · exact .inl ⟨h.1, hα, hsize, h.2, hz⟩
    · exact .inr ⟨hα, h⟩

/-- The inverse regular weighted chart reads the original C-end base coordinate
(X l.514–523). -/
theorem seamSevenWeightedChart_symm_bundle {q : ℂ × ℂ}
    (hq : q ∈ seamSevenWeightedChart.target) (hα : q.1 ≠ 0) (hβ : q.2 ≠ 0) :
    ∃ x : BundleSpace, seamSevenWeightedChart.symm q = OpenGlue.inl fillGlue x ∧
      BundleSpace.proj x = 1 + q.1 := by
  have hm : q ∈ seamSevenWeightedUnfilled.target := by
    rw [seamSevenWeightedUnfilled_target]
    rw [seamSevenWeightedChart_target] at hq
    exact ⟨hα, hq.1, hq.2.1, hβ, hq.2.2.1⟩
  have hmem := hm
  rw [seamSevenWeightedUnfilled, OpenPartialHomeomorph.trans_target,
    seamSevenBeforeFill_target, seamSevenProductChart_target] at hmem
  exact ⟨seamSevenBeforeFill.symm (fillInv q),
    OpenGlue.partialHomeomorph_symm_left seamSevenWeightedUnfilled
      seamSevenWeightedFill seamSevenWeighted_agree seamSevenWeighted_inj hm,
    seamSevenBeforeFill_symm_proj hmem.2.1.1 ⟨hmem.2.1.2, hmem.2.2⟩⟩

/-- Away from the exceptional axis, the weighted target gives the native
stationary C coordinates. -/
theorem fillInv_mem_seamSevenProductChart_target {q : ℂ × ℂ}
    (hq : q ∈ seamSevenWeightedChart.target) (hα : q.1 ≠ 0) (hβ : q.2 ≠ 0) :
    fillInv q ∈ seamSevenProductChart.target := by
  rw [seamSevenWeightedChart_target] at hq
  have ht : q ∈ seamSevenWeightedUnfilled.target := by
    rw [seamSevenWeightedUnfilled_target]
    exact ⟨hα, hq.1, hq.2.1, hβ, hq.2.2.1⟩
  rw [seamSevenWeightedUnfilled, OpenPartialHomeomorph.trans_target,
    seamSevenBeforeFill_target] at ht
  exact ht.2

/-- Off the exceptional axis, the weighted chart reads the original rotating C
region by the corner inverse formula (X l.505–523). -/
theorem seamSevenWeightedChart_symm_regular {q : ℂ × ℂ}
    (hq : q ∈ seamSevenWeightedChart.target) (hα : q.1 ≠ 0) (hβ : q.2 ≠ 0) :
    seamSevenWeightedChart.symm q = seamSevenProductChart.symm (fillInv q) := by
  have hm := hq
  rw [seamSevenWeightedChart_target] at hm
  have ht : q ∈ seamSevenWeightedUnfilled.target := by
    rw [seamSevenWeightedUnfilled_target]
    exact ⟨hα, hm.1, hm.2.1, hβ, hm.2.2.1⟩
  have h := OpenGlue.partialHomeomorph_symm_left seamSevenWeightedUnfilled
    seamSevenWeightedFill seamSevenWeighted_agree seamSevenWeighted_inj ht
  exact h

/-- The weighted chart agrees exactly with the original coordinate on the full fill block. -/
theorem fillBlock_mem_seamSevenWeightedChart_target (q : fillBlock) :
    q.val ∈ seamSevenWeightedChart.target := by
  rw [seamSevenWeightedChart, OpenGlue.partialHomeomorph_target, seamSevenWeightedFill_target]
  exact Or.inr q.property

theorem seamSevenWeightedChart_symm_fill (q : fillBlock) :
    seamSevenWeightedChart.symm q = OpenGlue.inr fillGlue q := by
  have hq : (q : ℂ × ℂ) ∈ seamSevenWeightedFill.target := by
    rw [seamSevenWeightedFill_target]
    exact q.property
  have h : seamSevenWeightedChart.symm q =
      OpenGlue.inr fillGlue (seamSevenWeightedFill.symm q) :=
    OpenGlue.partialHomeomorph_symm_right _ _ _ _ hq
  have hi : seamSevenWeightedFill q = (q : ℂ × ℂ) := rfl
  rw [← hi, seamSevenWeightedFill.left_inv (by simp [seamSevenWeightedFill])] at h
  simpa only [hi] using h

private theorem seamSevenWeightedUnfilled_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamSevenWeightedUnfilled
      seamSevenWeightedUnfilled.source ∧
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamSevenWeightedUnfilled.symm
      seamSevenWeightedUnfilled.target :=
  ⟨contDiffOn_fillMap.contMDiffOn.comp'
      (contMDiffOn_stationaryRegionChart seamSevenRegion seamSevenRegion_fixed),
    (contMDiffOn_stationaryRegionChart_symm seamSevenRegion seamSevenRegion_fixed).comp'
      contDiff_fillInv.contMDiff.contMDiffOn⟩

/-- The weighted chart and its inverse are smooth including the exceptional fiber. -/
theorem seamSevenWeightedChart_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamSevenWeightedChart
      seamSevenWeightedChart.source ∧
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamSevenWeightedChart.symm
      seamSevenWeightedChart.target :=
  by
    have hF : seamSevenWeightedFill = (OpenPartialHomeomorph.refl (ℂ × ℂ)).subtypeRestr
        (inferInstance : Nonempty fillBlock) := by
      simp [seamSevenWeightedFill, OpenPartialHomeomorph.subtypeRestr_def]
    have hf : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamSevenWeightedFill
        seamSevenWeightedFill.source := by
      rw [hF]
      exact (OpenPartialHomeomorph.refl (ℂ × ℂ)).contMDiffOn_subtypeRestr inferInstance
        contMDiffOn_id
    have hg : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamSevenWeightedFill.symm
        seamSevenWeightedFill.target := by
      rw [hF]
      exact (OpenPartialHomeomorph.refl (ℂ × ℂ)).contMDiffOn_subtypeRestr_symm inferInstance
        contMDiffOn_id
    exact ⟨OpenGlue.contMDiffOn_partialHomeomorph OSpace.contMDiffOn_fillGlue
      OSpace.contMDiffOn_fillGlue_symm _ _ _ _ seamSevenWeightedUnfilled_smooth.1 hf,
      OpenGlue.contMDiffOn_partialHomeomorph_symm OSpace.contMDiffOn_fillGlue
        OSpace.contMDiffOn_fillGlue_symm _ _ _ _ seamSevenWeightedUnfilled_smooth.2 hg⟩

end ExoticS4.KnotBar
