import ExoticS4.Paper.Manifold.CableSeamZeroOverlap

/-!
# The inner cable edges along seam zero

Along the intersection of seam zero and the B end, the distance of the
normalized B orbit to its deleted point is bounded by the base modulus.
This excludes the inner cylinder edge from the closure, uniformly in the
normal and angular parameters of seam zero. At C the compatible rotating sheet has raw
radius below one, including on the filled axis (X l.500–519, 619–623).
-/

open Set Topology

namespace ExoticS4.KnotBar

noncomputable section

open BarPantsCollar CableBar

/-- On the overlapping collars the normalized B orbit approaches its deleted value uniformly
in both the pants-circle and normal coordinates of seam zero. -/
theorem seamZero_taperedLeft_orbit_bound (p : Domain) (u : Section × Band)
    (hu : taperedEndCollars.left u = seamZeroBarCollar p) :
    ‖sectionOrbit (sectionEndExchange.symm u.1).val - 1‖ ≤ u.2.val / 6 - 1 / 12 := by
  let q := seamSixProduct.symm (reparametrizeB u)
  let x := seamZeroBarCollar p
  let w := (p.2.1 : ℂ) ^ 2
  have hcx : seamSixChart x = q.val := by
    change seamSixChart (seamZeroBarCollar p) = _
    rw [← hu]
    exact seamSixChart.right_inv (seamSixChart_target_eq.symm ▸ q.property)
  have hw : q.val.2 = w := by
    rw [show w = filledBase (seamZeroBarCollar p) from (seamZeroBarCollar_filledBase p).symm, ← hu]
    change _ = filledBase (bundleInclusion (seamSixBundleChart.symm q.val))
    rw [filledBase_bundle, seamSixBundleChart_symm_proj q.property]
  have hband : w ∈ baseEndAnnulus 0 := hw ▸ q.property.1
  have hz : ‖(p.2.1 : ℂ)‖ < 1 / 2 := by
    have hh := hband.2
    change ‖(p.2.1 : ℂ) ^ 2 - 0‖ < 1 / 4 at hh
    rw [sub_zero, norm_pow] at hh
    nlinarith [sq_nonneg (‖(p.2.1 : ℂ)‖ - 1 / 2)]
  have hn : w ≠ 1 := by
    intro he
    have hh := baseEndAnnulus_zero_re hband
    norm_num [he] at hh
  obtain ⟨f, hf, hb, hbound, hp⟩ := seamZeroBarCollar_inner_sheet_orbit p hn
  have her : seamSixOrbit q.val = f ^ 2 := by
    have readOrbit (r : ℂ) (hr : r ^ 2 = w) (hc : q.val = (f * r, w)) :
        seamSixOrbit q.val = f ^ 2 := by
      rw [hc, seamSixOrbit, mul_pow, hr, mul_div_cancel_right₀ _ (pow_ne_zero _ p.2.1.property.1)]
    rcases hp with ⟨ha, he⟩ | ⟨ha, he⟩
    · let v : blockA := ⟨(f,w), hf, ha⟩
      apply readOrbit _ (halfTurnRoot_sq w)
      rw [← hcx]
      change seamSixBundleChart (bundleOpenInclusion.symm (seamZeroBarCollar p)) = _
      rw [he, ptA_of_mem ⟨hf,ha⟩, show bundleOpenInclusion.symm (bundleInclusion (OpenGlue.inl bundleGlue v)) =
        OpenGlue.inl bundleGlue v from bundleOpenInclusion.left_inv (mem_univ _)]
      exact OpenGlue.partialHomeomorph_inl _ _ _ _ ((seamSixBlockAChart_source v).mpr ⟨hb,hband⟩)
    · let v : blockB := ⟨(f,w), hf, ha⟩
      apply readOrbit _ (halfTurnRootB_sq w)
      rw [← hcx]
      change seamSixBundleChart (bundleOpenInclusion.symm (seamZeroBarCollar p)) = _
      rw [he, ptB_of_mem ⟨hf,ha⟩, show bundleOpenInclusion.symm (bundleInclusion (OpenGlue.inr bundleGlue v)) =
        OpenGlue.inr bundleGlue v from bundleOpenInclusion.left_inv (mem_univ _)]
      exact OpenGlue.partialHomeomorph_inr _ _ _ _ ((seamSixBlockBChart_source v).mpr ⟨hb,hband⟩)
  have h := seamSixProduct_orbit q
  rw [her, seamSixProduct.apply_symm_apply] at h
  have hr := congrArg (fun v : LeftSection × LeftBand ↦ v.2.val)
    (seamSixProduct.apply_symm_apply (reparametrizeB u))
  change ‖q.val.2‖ = (reparametrizeB u).2.val at hr
  rw [hw, matchedEndCollars_left_radius] at hr
  change ‖sectionOrbit (reparametrizeB u).1.val - 1‖ ≤ _
  rw [h, ← hr]
  simpa only [w, norm_pow] using hbound hz

/-- No limit in the actual cable cylinder of seam-zero points entering at B can lie on
the inner B edge. The hidden angular coordinate and normal height may vary arbitrarily. -/
theorem seamZero_taperedLeft_closure_height {x : Cylinder}
    (hx : x ∈ closure (leftEnd '' {u : Section × Band | taperedEndCollars.left u ∈ range seamZeroBarCollar})) :
    (x.2 : ℝ) < -(1 / 2) := by
  let F : Cylinder → ℝ := fun v ↦ ‖sectionOrbit (sectionEndExchange.symm v.1).val - 1‖
  let G : Cylinder → ℝ := fun v ↦ -(v.2 : ℝ) / 6 - 1 / 12
  have hF : Continuous F := ((continuous_sectionOrbit.comp
    (continuous_subtypeVal.comp (sectionEndExchange.symm.continuous.comp continuous_fst))).sub continuous_const).norm
  have hG : Continuous G := ((continuous_subtypeVal.comp continuous_snd).neg.div_const 6).sub continuous_const
  have hb : F x ≤ G x := (isClosed_le hF hG).closure_subset ((closure_mono ?_) hx)
  · have hpos : 0 < F x := norm_pos_iff.mpr (sub_ne_zero.mpr (sectionEndExchange.symm x.1).property.2)
    change _ ≤ -(x.2 : ℝ) / 6 - 1 / 12 at hb
    linarith
  · rintro _ ⟨u, ⟨p,hp⟩, rfl⟩
    change ‖sectionOrbit (sectionEndExchange.symm u.1).val - 1‖ ≤ -(-(u.2 : ℝ)) / 6 - 1 / 12
    rw [neg_neg]
    exact seamZero_taperedLeft_orbit_bound p u hp.symm

/-- The seam-zero part of the actual C cable overlap has raw filling radius below one,
including on the exceptional axis. -/
theorem seamZero_taperedRight_radius_bound (p : Domain) (u : Section × Band)
    (hu : taperedEndCollars.right u = seamZeroBarCollar p) : ‖(taperedProduct u).val.2‖ < 1 := by
  let q := (taperedProduct u).val
  have ht := taperedBlock_subset (taperedProduct u)
  have he : seamZeroBarCollar p = seamSevenWeightedChart.symm q := hu.symm
  have hm := ht
  change q ∈ seamSevenWeightedChart.target at hm
  rw [seamSevenWeightedChart_target] at hm
  by_cases hα : q.1 = 0
  · have hf : q ∈ fillSet :=
      ⟨hm.1, hm.2.2.2.resolve_left (fun h ↦ h.1 hα)⟩
    exact seamZeroBarCollar_coreC_radius p ⟨q,hf⟩ hα (he.trans (seamSevenWeightedChart_symm_fill ⟨q,hf⟩))
  · have hβ : q.2 ≠ 0 := by
      rcases hm.2.2.2 with h | h
      · exact h.2
      · exact norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans h.1)
    apply seamZeroBarCollar_regularC_radius p q _ (he.trans (seamSevenWeightedChart_symm_regular ht hα hβ))
    rw [seamSevenProductChart_target]
    have hnorm : ‖(fillInv q).1 - 2‖ = ‖seamSevenOrbitValue q - 1‖ := by
      unfold fillInv seamSevenOrbitValue
      congr 1
      ring
    refine ⟨⟨?_, hnorm ▸ hm.2.1⟩, ?_⟩
    · simp only [punctures, mem_insert_iff, mem_singleton_iff, fillInv]
      rintro (h | h | h)
      · have ho : seamSevenOrbitValue q - 1 = -3 := by unfold seamSevenOrbitValue; linear_combination h
        have hn := hm.2.1
        rw [ho, norm_neg] at hn
        norm_num at hn
      · exact (mul_ne_zero (pow_ne_zero 2 hα) hβ) (show q.1 ^ 2 * q.2 = 0 by linear_combination h)
      · exact hm.2.2.1 (show q.1 ^ 2 * q.2 = 2 by linear_combination h)
    · change 0 < ‖1 + q.1 - 1‖ ∧ ‖1 + q.1 - 1‖ < 1 / 4
      simpa only [add_sub_cancel_left] using And.intro (norm_pos_iff.mpr hα) hm.1

/-- The closure of the seam-zero overlap at the positive cylinder end stays at height at
least `3/2`. The unfilled rotating region and the filled axis obey the same bound. -/
theorem seamZero_taperedRight_closure_height {x : Cylinder}
    (hx : x ∈ closure (rightEnd '' {u : Section × Band | taperedEndCollars.right u ∈ range seamZeroBarCollar})) :
    3 / 2 ≤ (x.2 : ℝ) := by
  apply (isClosed_le (continuous_const (y := 3 / 2)) (continuous_subtypeVal.comp
    (continuous_snd : Continuous (Prod.snd : Cylinder → Height)))).closure_subset ((closure_mono ?_) hx)
  rintro _ ⟨u, ⟨p,hp⟩, rfl⟩
  have hr := seamZero_taperedRight_radius_bound p u hp.symm
  rw [taperedProduct_radius] at hr
  let z := sectionOrbit u.1.val
  change 5 / 2 - u.2.val + 200 * Complex.normSq z +
    Complex.normSq z * ((2 - u.2.val) / (u.2.val - 1 / 2)) < 1 at hr
  have hz := Complex.normSq_nonneg z
  have hdiv := div_nonneg (sub_nonneg.mpr u.2.property.2.le) (sub_nonneg.mpr u.2.property.1.le)
  change 3 / 2 ≤ u.2.val
  linarith [mul_nonneg hz hdiv]

end

end ExoticS4.KnotBar
