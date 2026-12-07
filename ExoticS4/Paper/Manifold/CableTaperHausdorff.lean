import ExoticS4.Paper.Manifold.CableTaper
import ExoticS4.Paper.Manifold.CoreWinding

/-!
# The Hausdorff tapered cable attachment

At the inner B edge the bundle base tends to the deleted point 0. At the
inner C edge the filled base tends to 1, but the raw filling radius tends
to at least 2. The filling above 1 has radius strictly less than 2.
This checks closedness of the graph for X l.619–623.
-/

set_option autoImplicit false

open Set Filter Topology

namespace ExoticS4.KnotBar.CableBar

noncomputable section

private def height (p : OSpace × Cylinder) : ℝ := p.2.2.val

private theorem continuous_height : Continuous height :=
  continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)

private theorem left_base_norm (p : Section × Band) :
    ‖filledBase (taperedEndCollars.left p)‖ = p.2.val / 6 - 1 / 12 := by
  let q := seamSixProduct.symm (reparametrizeB p)
  have h := congrArg (fun a : LeftSection × LeftBand ↦ a.2.val)
    (seamSixProduct.apply_symm_apply (reparametrizeB p))
  change ‖q.val.2‖ = (reparametrizeB p).2.val at h
  change ‖filledBase (bundleInclusion (seamSixBundleChart.symm q.val))‖ = _
  rw [filledBase_bundle, seamSixBundleChart_symm_proj q.property, h,
    matchedEndCollars_left_radius]

private theorem right_chart (p : Section × Band) :
    seamSevenWeightedChart (taperedRightCollar p) = (taperedProduct p).val :=
  seamSevenWeightedChart.right_inv (taperedBlock_subset (taperedProduct p))

/-- The original C base of a point in the tapered right end. -/
theorem taperedRightCollar_base (p : Section × Band) :
    filledBase (taperedRightCollar p) = 1 + (taperedProduct p).val.1 := by
  let q := (taperedProduct p).val
  have ht := taperedBlock_subset (taperedProduct p)
  have hz : q.2 ≠ 0 := by
    rw [seamSevenWeightedChart_target] at ht
    rcases ht.2.2.2 with h | h
    · exact h.2
    · exact norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans h.1)
  by_cases hα : q.1 = 0
  · have hf : q ∈ fillSet := by
      rw [seamSevenWeightedChart_target] at ht
      exact ⟨ht.1, ht.2.2.2.resolve_left (fun h ↦ h.1 hα)⟩
    exact congrArg filledBase (seamSevenWeightedChart_symm_fill ⟨q, hf⟩)
  · obtain ⟨x, hx, he⟩ := seamSevenWeightedChart_symm_bundle ht hα hz
    exact (congrArg filledBase hx).trans he

private theorem filledBase_one_chart {x : OSpace} (hx : filledBase x = 1) :
    x ∈ seamSevenWeightedChart.source ∧ ‖(seamSevenWeightedChart x).2‖ < 2 := by
  have hu : x ∈ range (OpenGlue.inl fillGlue) ∪ range (OpenGlue.inr fillGlue) :=
    (OpenGlue.range_inl_union_range_inr (e := fillGlue)).symm ▸ mem_univ x
  rcases hu with ⟨y, rfl⟩ | ⟨q, rfl⟩
  · have hy : BundleSpace.proj y ∈ {w : ℂ | w ≠ 0 ∧ w ≠ 1} := by
      rw [← BundleSpace.range_proj]
      exact mem_range_self y
    exact (hy.2 hx).elim
  · have ht := fillBlock_mem_seamSevenWeightedChart_target q
    rw [← seamSevenWeightedChart_symm_fill q, seamSevenWeightedChart.right_inv ht]
    exact ⟨seamSevenWeightedChart.map_target ht, q.property.2.2⟩

private theorem right_radius_lower (p : Section × Band) :
    5 / 2 - p.2.val ≤ ‖(taperedProduct p).val.2‖ := by
  rw [taperedProduct_radius, taperedRadius]
  have hr := p.2.property
  have hm := mul_nonneg (Complex.normSq_nonneg (sectionOrbit p.1.val))
    (div_nonneg (sub_nonneg.mpr hr.2.le) (sub_nonneg.mpr hr.1.le))
  linarith [Complex.normSq_nonneg (sectionOrbit p.1.val)]

/-- The C base tends to 1 at the inner edge of the tapered right end. -/
theorem taperedRightCollar_edge_estimate (p : Section × Band) :
    (2 - p.2.val) * ‖filledBase (taperedRightCollar p) - 1‖ ^ 4 / 2 ≤ p.2.val - 1 / 2 := by
  let q := (taperedProduct p).val
  let r := p.2.val
  let z := sectionOrbit p.1.val
  have hr := p.2.property
  have hρ : 1 / 2 ≤ ‖q.2‖ := by linarith [right_radius_lower p, hr.2]
  have ho : seamSevenOrbitValue q = z := taperedProduct_orbit p
  rw [taperedRightCollar_base, add_sub_cancel_left]
  change (2 - r) * ‖q.1‖ ^ 4 / 2 ≤ r - 1 / 2
  have hd : Complex.normSq z = ‖q.1‖ ^ 4 * ‖q.2‖ ^ 2 := by
    rw [← ho, Complex.normSq_eq_norm_sq, seamSevenOrbitValue, norm_mul, norm_pow]
    ring
  have h : Complex.normSq z * ((2 - r) / (r - 1 / 2)) ≤ ‖q.2‖ := by
    rw [show ‖q.2‖ = taperedRadius z p.2 from taperedProduct_radius p, taperedRadius]
    linarith [Complex.normSq_nonneg z, hr.2]
  have ht : 0 < r - 1 / 2 := sub_pos.mpr hr.1
  have h' : (2 - r) * ‖q.1‖ ^ 4 * ‖q.2‖ ≤ r - 1 / 2 := by
    rw [hd, ← mul_div_assoc, div_le_iff₀ ht] at h
    apply le_of_mul_le_mul_right _ (show 0 < ‖q.2‖ by linarith)
    convert h using 1 <;> ring
  calc
    _ = ((2 - r) * ‖q.1‖ ^ 4) * (1 / 2) := by ring
    _ ≤ (2 - r) * ‖q.1‖ ^ 4 * ‖q.2‖ :=
      mul_le_mul_of_nonneg_left hρ (mul_nonneg (sub_nonneg.mpr hr.2.le) (by positivity))
    _ ≤ _ := h'

private theorem isClosed_collar_graph
    (c : Section × Band → OSpace) (hc : Continuous c)
    (e : Section × Band → Cylinder) (he : IsOpenEmbedding e)
    (h : ∀ p ∈ closure (range fun a ↦ (c a, e a)), p.2 ∈ range e) :
    IsClosed (range fun a ↦ (c a, e a)) := by
  classical
  apply isClosed_of_closure_subset
  intro p hp
  let E := he.toOpenPartialHomeomorph e
  obtain ⟨a, ha⟩ := h p hp
  have hT : p.2 ∈ E.target := ⟨a, mem_univ _, ha⟩
  have hcont : ContinuousAt (fun q : OSpace × Cylinder ↦ c (E.symm q.2)) p :=
    hc.continuousAt.comp
      ((E.continuousOn_symm.continuousAt (E.open_target.mem_nhds hT)).comp
        continuous_snd.continuousAt)
  have hf : ∃ᶠ q in 𝓝 p, c (E.symm q.2) = q.1 :=
    (mem_closure_iff_frequently.mp hp).mono fun q hq ↦ by
      rcases hq with ⟨b, rfl⟩
      change c (E.symm (E b)) = c b
      rw [E.left_inv (mem_univ b)]
  have hp₁ := tendsto_nhds_unique_of_frequently_eq hcont continuous_fst.continuousAt hf
  exact ⟨E.symm p.2, Prod.ext hp₁ (E.right_inv hT)⟩

private theorem left_graph_closed :
    IsClosed (range fun a ↦ (taperedEndCollars.left a, leftEnd a)) := by
  apply isClosed_collar_graph _ taperedEndCollars.left_open.continuous _ isOpenEmbedding_leftEnd
  intro p hp
  have he : ‖filledBase p.1‖ = -height p / 6 - 1 / 12 := by
    apply (isClosed_eq (filledBase.continuous.comp continuous_fst).norm
      (continuous_height.neg.div_const 6 |>.sub continuous_const)).closure_subset ((closure_mono ?_) hp)
    rintro _ ⟨a, rfl⟩
    change ‖filledBase (taperedEndCollars.left a)‖ = -(-a.2.val) / 6 - 1 / 12
    rw [neg_neg]
    exact left_base_norm a
  have hn := norm_pos_iff.mpr (filledBase_ne_zero p.1)
  have hlow : 1 / 2 < -height p := by linarith
  have hhigh : -height p < 2 := by
    have hh := p.2.2.property.1
    change -2 < height p at hh
    linarith
  exact ⟨(p.2.1, ⟨-height p, hlow, hhigh⟩), Prod.ext rfl (Subtype.ext (neg_neg _))⟩

private theorem right_graph_closed :
    IsClosed (range fun a ↦ (taperedRightCollar a, rightEnd a)) := by
  apply isClosed_collar_graph _ isOpenEmbedding_taperedRightCollar.continuous _
    isOpenEmbedding_rightEnd
  intro p hp
  have hlo : 1 / 2 ≤ height p := by
    apply (isClosed_le continuous_const continuous_height).closure_subset ((closure_mono ?_) hp)
    rintro _ ⟨a, rfl⟩
    exact a.2.property.1.le
  have hhigh : height p < 2 := p.2.2.property.2
  have hne : height p ≠ 1 / 2 := by
    intro he
    have hb : (2 - height p) * ‖filledBase p.1 - 1‖ ^ 4 / 2 ≤ height p - 1 / 2 := by
      have hcont : Continuous (fun u : OSpace × Cylinder ↦
          (2 - height u) * ‖filledBase u.1 - 1‖ ^ 4 / 2) :=
        (((continuous_const.sub continuous_height).mul
          (((filledBase.continuous.comp continuous_fst).sub continuous_const).norm.pow 4))).div_const 2
      apply (isClosed_le hcont (continuous_height.sub continuous_const)).closure_subset
        ((closure_mono ?_) hp)
      rintro _ ⟨a, rfl⟩
      exact taperedRightCollar_edge_estimate a
    have hx : filledBase p.1 = 1 := by
      by_contra! h
      have hh := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)) 4
      rw [he] at hb
      linarith
    obtain ⟨hs, hr⟩ := filledBase_one_chart hx
    have hcont : ContinuousAt (fun u : OSpace × Cylinder ↦
        ‖(seamSevenWeightedChart u.1).2‖ - (5 / 2 - height u)) p :=
      (continuous_snd.continuousAt.comp
        ((seamSevenWeightedChart.continuousOn.continuousAt
          (seamSevenWeightedChart.open_source.mem_nhds hs)).comp continuous_fst.continuousAt)).norm.sub
        (continuousAt_const.sub continuous_height.continuousAt)
    have hf : ∃ᶠ q in 𝓝 p,
        0 ≤ ‖(seamSevenWeightedChart q.1).2‖ - (5 / 2 - height q) :=
      (mem_closure_iff_frequently.mp hp).mono fun q hq ↦ by
        rcases hq with ⟨a, rfl⟩
        change 0 ≤ ‖(seamSevenWeightedChart (taperedRightCollar a)).2‖ - (5 / 2 - a.2.val)
        rw [right_chart]
        exact sub_nonneg.mpr (right_radius_lower a)
    have hlim : 0 ≤ ‖(seamSevenWeightedChart p.1).2‖ - (5 / 2 - height p) :=
      ge_of_tendsto_of_frequently hcont hf
    rw [he] at hlim
    linarith
  exact ⟨(p.2.1, ⟨height p, lt_of_le_of_ne hlo (Ne.symm hne), hhigh⟩), rfl⟩

/-- The tapered bar 67 has a closed attaching graph (X l.619–623). -/
theorem taperedAttachment_graph_closed :
    IsClosed (OpenGlue.graph (attachment taperedEndCollars)) := by
  rw [attachment_graph]
  exact left_graph_closed.union right_graph_closed

/-- The tapered cable attachment is Hausdorff (X l.619–623). -/
instance taperedSpace_t2Space : T2Space TaperedSpace :=
  OpenGlue.t2Space taperedAttachment_graph_closed

end

end ExoticS4.KnotBar.CableBar
