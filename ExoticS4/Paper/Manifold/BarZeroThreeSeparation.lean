import ExoticS4.Paper.Manifold.SeamThreeClosed
import ExoticS4.Paper.Manifold.SeamZeroClosed
import ExoticS4.Paper.Manifold.SeamBasing
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Separating seam zero from the inward end of seam three

In a slit block the seam-zero native fiber approaches an exchanged puncture
at a rate bounded by the inverse base modulus. The inverse framed changes of
coordinates preserve this bound uniformly in the angle. Thus the tapered
seam-three collar can meet seam zero only at bounded base modulus
(X l.496–504, 610–623).
-/

noncomputable section

open Set Topology
open scoped ContDiff Manifold NNReal

namespace ExoticS4.KnotBar

open BarPantsCollar

private def invariant (q : ℂ × ℂ) : ℂ := q.1 ^ 2 * q.2

private abbrev clockInterval := Icc (-(1 / 2) : ℝ) (3 / 2)

private theorem clock_mem (w : ℂ) : aEndClock w ∈ clockInterval := by
  have h₁ := (div_le_one Real.pi_pos).mpr (Complex.arg_le_pi (-w))
  have h₂ : -(1 : ℝ) < Complex.arg (-w) / Real.pi := (lt_div_iff₀ Real.pi_pos).mpr
    (by simpa using Complex.neg_pi_lt_arg (-w))
  exact ⟨by unfold aEndClock; linarith, by unfold aEndClock; linarith⟩

private def motions (K : AEndFramedIsotopy) : Fin 3 → AEndPlaneMotion ℝ :=
  ![aEndLowerMotion K, aEndLeftMotion K, aEndRightTwist]

private theorem inverse_mark (K : AEndFramedIsotopy) (i : Fin 3) (t : ℝ) {e : ℂ}
    (he : e = 1 ∨ e = -1) : (((motions K i).atTime t).symm e - 1) ^ 2 = 4 := by
  obtain ⟨hrn, _, hrp⟩ := rightHalfTwist_punctures
  obtain ⟨hfn, hfp, _⟩ := fullTwist_punctures (s := -1) (.inr rfl)
  obtain ⟨hhn, hhp, _⟩ := halfTwist_punctures (s := -1) (.inr rfl)
  have hK₁ := K.fixed t (-1) (by simp [punctures])
  have hK₃ := K.fixed t 3 (by simp [punctures])
  have aux {F : ℂ ≃ₘ[ℝ] ℂ} {g y : ℂ} (h : F g = y) (hg : (g - 1) ^ 2 = 4) :
      (F.symm y - 1) ^ 2 = 4 := by rw [← h, Diffeomorph.symm_apply_apply, hg]
  fin_cases i
  · change (((aEndLowerMotion K).atTime t).symm e - 1) ^ 2 = 4
    rcases he with rfl | rfl
    · apply aux (g := 3) _ (by norm_num)
      rw [aEndLowerMotion_apply, hK₃, hrp, hfp]
    · apply aux (g := -1) _ (by norm_num)
      rw [aEndLowerMotion_apply, hK₁, hrn, hfn]
  · change (((aEndLeftMotion K).atTime t).symm e - 1) ^ 2 = 4
    rcases he with rfl | rfl
    · apply aux (g := -1) _ (by norm_num)
      rw [aEndLeftMotion_apply, hK₁, hrn, aEndReturn, hfn, hhn]
    · apply aux (g := 3) _ (by norm_num)
      rw [aEndLeftMotion_apply, hK₃, hrp, aEndReturn, hfp, hhp]
  · change ((aEndRightTwist.atTime t).symm e - 1) ^ 2 = 4
    rcases he with rfl | rfl
    · exact aux hrp (by norm_num)
    · exact aux hrn (by norm_num)

private theorem inverse_lipschitz (F : AEndPlaneMotion ℝ) :
    ∃ L : ℝ≥0, ∀ t ∈ clockInterval, ∀ f e : ℂ, ‖f‖ ≤ 4 → ‖e‖ ≤ 4 →
      ‖((F.atTime t).symm f - 1) ^ 2 - ((F.atTime t).symm e - 1) ^ 2‖ ≤ L * ‖f - e‖ := by
  let S := clockInterval ×ˢ Metric.closedBall (0 : ℂ) 4
  have hs : ContDiff ℝ ∞ (fun q : ℝ × ℂ ↦ ((F.atTime q.1).symm q.2 - 1) ^ 2) :=
    (F.smooth_symm.sub contDiff_const).pow 2
  obtain ⟨L, hL⟩ := hs.contDiffOn.exists_lipschitzOnWith (s := S) (by simp)
    ((convex_Icc _ _).prod (convex_closedBall _ _)) (isCompact_Icc.prod (isCompact_closedBall _ _))
  refine ⟨L, fun t ht f e hf he ↦ ?_⟩
  have h := hL.dist_le_mul (x := (t, f)) (y := (t, e))
    ⟨ht, by simpa [Metric.mem_closedBall] using hf⟩ ⟨ht, by simpa [Metric.mem_closedBall] using he⟩
  have hd : dist (t, f) (t, e) = dist f e := by rw [Prod.dist_eq]; simp
  rw [hd] at h
  simpa only [dist_eq_norm] using h

private theorem sector_bound (K : AEndFramedIsotopy) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (i : Fin 3) (t : ℝ), t ∈ clockInterval → ∀ g e : ℂ,
      e = 1 ∨ e = -1 → ‖(motions K i).atTime t g - e‖ ≤ 1 →
      ‖(g - 1) ^ 2 - 4‖ ≤ L * ‖(motions K i).atTime t g - e‖ := by
  choose L hL using fun i : Fin 3 ↦ inverse_lipschitz (motions K i)
  let C := (Finset.univ.sup L : ℝ≥0)
  refine ⟨C, C.coe_nonneg, fun i t ht g e he hnear ↦ ?_⟩
  let f := (motions K i).atTime t g
  have he₁ : ‖e‖ = 1 := he.elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
  have hf : ‖f‖ ≤ 2 := by
    calc
      ‖f‖ = ‖f - e + e‖ := by rw [sub_add_cancel]
      _ ≤ ‖f - e‖ + ‖e‖ := norm_add_le _ _
      _ ≤ 2 := by linarith [show ‖f - e‖ ≤ 1 from hnear]
  have h := hL i t ht f e (by linarith) (by linarith)
  rw [inverse_mark K i t he] at h
  change ‖(((motions K i).atTime t).symm ((motions K i).atTime t g) - 1) ^ 2 - 4‖ ≤ _ at h
  rw [Diffeomorph.symm_apply_apply] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (show (L i : ℝ) ≤ C by exact_mod_cast Finset.le_sup (f := L) (Finset.mem_univ i)) (norm_nonneg _))

private abbrev K := aEndFramedIsotopy

private def reads (f : ℂ) (q : ℂ × ℂ) : Prop :=
  ∃ (i : Fin 3) (t : ℝ) (g : ℂ), t ∈ clockInterval ∧
    (motions K i).atTime t g = f ∧ (g - 1) ^ 2 = invariant q

private theorem reads_first {f w : ℂ} (hf : f ∉ punctures) (hb : w ∈ baseA) (hw : 1 < ‖w‖) :
    reads f (aEndChart (bundleInclusion (ptA (f, w)))) := by
  let x : blockA := ⟨(f,w),hf,hb⟩
  let e := aEndFirstCoordinates K
  let q := e x.val
  have hx := (aEndBlockAChart_source K x).mpr hw
  have h : x.val ∈ e.source := by
    simpa only [aEndBlockAChart, OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hx
  have hchart : aEndChart (bundleInclusion (ptA (f,w))) = q := by
    rw [ptA_of_mem ⟨hf,hb⟩]
    change aEndBundleChart (bundleOpenInclusion.symm (bundleOpenInclusion (OpenGlue.inl bundleGlue x))) = q
    refine (congrArg aEndBundleChart (bundleOpenInclusion.left_inv (x := (OpenGlue.inl bundleGlue x : BundleSpace))
      (bundleInclusion_source ▸ mem_univ _))).trans ?_
    exact OpenGlue.partialHomeomorph_inl _ _ (aEndBlock_agree K) (aEndBlock_inj K) hx
  rw [hchart]
  let g := 1 + q.1 * aEndLeftRoot q.2
  have he := (aEndFirstCoordinates_symm K (e.map_source h)).symm.trans (e.left_inv h)
  have he₁ : aEndFirstSector K q.2 g = f := congrArg Prod.fst he
  have hI : (g - 1) ^ 2 = invariant q := by
    rw [show g - 1 = q.1 * aEndLeftRoot q.2 by dsimp [g]; ring, mul_pow, aEndLeftRoot_sq]
    rfl
  by_cases hi : q.2.im < 0
  · exact ⟨0, aEndClock q.2, g, clock_mem _, by
      change (aEndLowerMotion K).atTime _ _ = _
      simpa only [aEndLowerMotion_apply, aEndFirstSector, hi, ite_true] using he₁, hI⟩
  · exact ⟨1, aEndClock q.2, g, clock_mem _, by
      change (aEndLeftMotion K).atTime _ _ = _
      simpa only [aEndLeftMotion_apply, aEndFirstSector, hi, ite_false] using he₁, hI⟩

private theorem reads_second {f w : ℂ} (hf : f ∉ punctures) (hb : w ∈ baseB) (hw : 1 < ‖w‖) :
    reads f (aEndChart (bundleInclusion (ptB (f, w)))) := by
  let x : blockB := ⟨(f,w),hf,hb⟩
  let e := aEndSecondCoordinates K
  let q := e x.val
  have hx := (aEndBlockBChart_source K x).mpr hw
  have h : x.val ∈ e.source := by
    simpa only [aEndBlockBChart, OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hx
  have hchart : aEndChart (bundleInclusion (ptB (f,w))) = q := by
    rw [ptB_of_mem ⟨hf,hb⟩]
    change aEndBundleChart (bundleOpenInclusion.symm (bundleOpenInclusion (OpenGlue.inr bundleGlue x))) = q
    refine (congrArg aEndBundleChart (bundleOpenInclusion.left_inv (x := (OpenGlue.inr bundleGlue x : BundleSpace))
      (bundleInclusion_source ▸ mem_univ _))).trans ?_
    exact OpenGlue.partialHomeomorph_inr _ _ (aEndBlock_agree K) (aEndBlock_inj K) hx
  rw [hchart]
  let g := 1 + q.1 * aEndSecondRoot q.2
  have he := (aEndSecondCoordinates_symm K (e.map_source h)).symm.trans (e.left_inv h)
  have he₁ : aEndSecondSector K q.2 g = f := congrArg Prod.fst he
  have hI : (g - 1) ^ 2 = invariant q := by
    rw [show g - 1 = q.1 * aEndSecondRoot q.2 by dsimp [g]; ring, mul_pow, aEndSecondRoot_sq]
    rfl
  by_cases hi : q.2.re < 1 / 2
  · exact ⟨1, aEndClock q.2, g, clock_mem _, by
      change (aEndLeftMotion K).atTime _ _ = _
      simpa only [aEndLeftMotion_apply, aEndSecondSector, hi, ite_true] using he₁, hI⟩
  · exact ⟨2, 0, g, by constructor <;> norm_num, by
      change rightHalfTwist g = _
      simpa only [aEndSecondSector, hi, ite_false] using he₁, hI⟩

/-- On seam zero the A-end invariant approaches the exchanged puncture at least
as fast as the inverse modulus of the original bundle base (X l.496–519). -/
theorem seamZeroBarCollar_invariant_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Domain, let x := seamZeroBarCollar p
      256 < ‖filledBase x‖ →
      ‖filledBase x‖ * ‖(aEndChart x).1 ^ 2 * (aEndChart x).2 - 4‖ ≤ C := by
  obtain ⟨C, hC, hL⟩ := sector_bound K
  refine ⟨C,hC,fun p hr ↦ ?_⟩
  let x := seamZeroBarCollar p
  let w := filledBase x
  have hw : 1 < ‖w‖ := by linarith
  obtain ⟨f,e,he,hf,hsmall,hp⟩ := seamZeroBarCollar_outer_sheet p hr
  have ha : reads f (aEndChart x) := by
    rcases hp with ⟨hb,hx⟩ | ⟨hb,hx⟩
    · exact (congrArg (fun z ↦ reads f (aEndChart z)) hx).mpr (reads_first hf hb hw)
    · exact (congrArg (fun z ↦ reads f (aEndChart z)) hx).mpr (reads_second hf hb hw)
  obtain ⟨i,t,g,ht,hg,hI⟩ := ha
  have hn : ‖f - e‖ ≤ 1 :=
    (le_mul_of_one_le_right (norm_nonneg _) hw.le).trans hsmall
  have h := hL i t ht g e he (hg.symm ▸ hn)
  rw [hg, hI] at h
  change ‖w‖ * ‖invariant (aEndChart x) - 4‖ ≤ C
  calc
    _ ≤ ‖w‖ * (C * ‖f - e‖) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = C * (‖f - e‖ * ‖w‖) := by ring
    _ ≤ C := mul_le_of_le_one_right hC hsmall

/-- A sufficiently low normal-height subcollar of seam three is disjoint from
the entire seam-zero collar in the filled core (X l.610–623). -/
theorem exists_disjoint_seamZero_seamThree_subcollar :
    ∃ R : ℝ, Disjoint (range seamZeroBarCollar)
      (seamThreeBarCollar '' {p : Domain | p.2.2 < R}) := by
  obtain ⟨C, hC, hbound⟩ := seamZeroBarCollar_invariant_bound
  let δ := 1 / (C + 2) ^ 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ₁ : δ < 1 := (div_lt_one (by positivity)).mpr (by nlinarith [sq_nonneg C])
  refine ⟨unitLogit δ, Set.disjoint_left.mpr ?_⟩
  rintro x ⟨p,rfl⟩ ⟨v,hv,heq⟩
  let x := seamThreeBarCollar v
  let r := ‖filledBase x‖
  let z : ℂ := v.2.1
  let σ := unitSigmoid v.2.2
  have hr : 256 < r := seamThreeBarCollar_base_bound v
  have hr₁ : 1 < r := by linarith
  have hσ : σ ≤ δ := by
    have hh := unitSigmoid_strictMono (show v.2.2 < unitLogit δ from hv)
    rw [unitSigmoid_unitLogit hδ hδ₁] at hh
    exact hh.le
  have hx : x ∈ aEndChart.source := ((mem_seamThreeBarCollar_target _).mp
    (seamThreeBarCollar.map_source (seamThreeBarCollar_source ▸ mem_univ v))).1
  have hrad : (Real.sqrt r)⁻¹ = (1 / 16 : ℝ) * σ * pantsTaper z := by
    change (Real.sqrt ‖filledBase x‖)⁻¹ = fiberSeamRadius _ _
    rw [← aEndChart_snd_eq_filledBase hx]
    exact seamThreeBarCollar_radius v
  have heI : (aEndChart x).1 ^ 2 * (aEndChart x).2 = 4 * z :=
    congrArg Prod.snd (seamThreeBarCollar_coordinates v)
  have h := hbound p (heq ▸ hr)
  change ‖filledBase (seamZeroBarCollar p)‖ * ‖(aEndChart (seamZeroBarCollar p)).1 ^ 2 *
    (aEndChart (seamZeroBarCollar p)).2 - 4‖ ≤ C at h
  rw [← heq] at h
  change r * ‖(aEndChart x).1 ^ 2 * (aEndChart x).2 - 4‖ ≤ C at h
  rw [heI, show 4 * z - 4 = 4 * (z - 1) by ring, norm_mul] at h
  norm_num at h
  have hz : r * ‖z - 1‖ ≤ C := by nlinarith [mul_nonneg (by linarith : 0 ≤ r) (norm_nonneg (z - 1))]
  have hτ : (Real.sqrt r)⁻¹ ≤ σ * ‖z - 1‖ ^ 2 := by
    rw [hrad]
    have hσ₀ : 0 ≤ σ := (unitSigmoid_pos _).le
    calc
      _ ≤ σ * pantsTaper z := by nlinarith [mul_nonneg hσ₀ (pantsTaper_nonneg z)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pantsTaper_le_sub_one_sq z) hσ₀
  have hr₀ : 0 < r := by linarith
  have hsq := pow_le_pow_left₀ (mul_nonneg hr₀.le (norm_nonneg (z-1))) hz 2
  have hhi : (Real.sqrt r)⁻¹ * r ^ 2 ≤ 1 := calc
    _ ≤ (σ * ‖z - 1‖ ^ 2) * r ^ 2 := mul_le_mul_of_nonneg_right hτ (sq_nonneg _)
    _ = σ * (r * ‖z - 1‖) ^ 2 := by ring
    _ ≤ σ * C ^ 2 := mul_le_mul_of_nonneg_left hsq (unitSigmoid_pos _).le
    _ ≤ δ * C ^ 2 := mul_le_mul_of_nonneg_right hσ (sq_nonneg _)
    _ ≤ 1 := by dsimp [δ]; rw [one_div, inv_mul_eq_div, div_le_one (by positivity)]; nlinarith
  rw [inv_mul_eq_div, div_le_one (Real.sqrt_pos.mpr hr₀)] at hhi
  have hsqrt := Real.sqrt_le_self_iff.mpr (Or.inr hr₁.le)
  nlinarith [sq_nonneg (r - 1)]

/-- Each A-end sector sends its middle model puncture to the stationary y puncture. -/
private theorem inverse_mark_y (i : Fin 3) (t : ℝ) :
    (((motions K i).atTime t).symm 3 - 1) ^ 2 = 0 := by
  have hm : (motions K i).atTime t 1 = 3 := by
    have hK := K.fixed t 1 (by simp [punctures])
    have hr := rightHalfTwist_punctures.2.1
    have hf := (fullTwist_punctures (s := -1) (.inr rfl)).2.2
    have hh := (halfTwist_punctures (s := -1) (.inr rfl)).2.2
    fin_cases i
    · change (aEndLowerMotion K).atTime t 1 = 3
      rw [aEndLowerMotion_apply, hK, hr, hf]
    · change (aEndLeftMotion K).atTime t 1 = 3
      rw [aEndLeftMotion_apply, hK, hr, aEndReturn, hf, hh]
    · exact hr
  rw [← hm, Diffeomorph.symm_apply_apply, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)]

private theorem stationaryBase (U : TopologicalSpace.Opens (ℂ × ℂ))
    (hU : ∀ w f, (f,w) ∈ U → pw (-1) w f = f) {q : ℂ × ℂ}
    (hq : q ∈ (stationaryRegionOSpaceChart U hU).target) :
    filledBase ((stationaryRegionOSpaceChart U hU).symm q) = q.2 := by
  rw [stationaryRegionOSpaceChart_target, stationaryRegionChart_target] at hq
  change BundleSpace.proj ((stationaryRegionChart U hU).symm q) = _
  rcases (Set.ext_iff.mp baseA_union_baseB q.2).mpr hq.2.2 with hA | hB
  · rw [stationaryRegionChart_symm_of_mem_baseA U hU q hq.1 hA hq.2.1]
    rfl
  · rw [stationaryRegionChart_symm_of_mem_baseB U hU q hq.1 hB hq.2.1]
    rfl

private theorem stationaryReads (U : TopologicalSpace.Opens (ℂ × ℂ))
    (hU : ∀ w f, (f,w) ∈ U → pw (-1) w f = f) {q : ℂ × ℂ}
    (hq : q ∈ (stationaryRegionOSpaceChart U hU).target) (hw : 1 < ‖q.2‖) :
    reads q.1 (aEndChart ((stationaryRegionOSpaceChart U hU).symm q)) := by
  rw [stationaryRegionOSpaceChart_target, stationaryRegionChart_target] at hq
  rcases (Set.ext_iff.mp baseA_union_baseB q.2).mpr hq.2.2 with hA | hB
  · rw [stationaryRegionOSpaceChart_symm_ptA (hfix := hU) ⟨hq.1,hA⟩ hq.2.1]
    exact reads_first hq.1 hA hw
  · rw [stationaryRegionOSpaceChart_symm_ptB (hfix := hU) ⟨hq.1,hB⟩ hq.2.1]
    exact reads_second hq.1 hB hw

private theorem seamOne_invariant_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Domain, let x := seamOneCollar p
      1 < ‖filledBase x‖ → ‖filledBase x‖ * ‖invariant (aEndChart x)‖ ≤ C ∧
        ‖invariant (aEndChart x)‖ ≤ C * ‖(seamOneCoord p).1 - 3‖ := by
  choose L hL using fun i : Fin 3 ↦ inverse_lipschitz (motions K i)
  let C := (Finset.univ.sup L : ℝ≥0)
  refine ⟨C, C.coe_nonneg, ?_⟩
  intro p x hw
  let q := seamOneCoord p
  have hq : q ∈ seamOneImage := seamOneCoord_mem p
  have he : x = (stationaryRegionOSpaceChart (stationaryFiberRegion seamOneFiber)
      (fun w f h ↦ seamOneFiber_fixed w f h)).symm q := seamOneChart_symm_eq_region _ hq
  have hs : filledBase x = q.2 := (congrArg filledBase he).trans
    (stationaryBase _ _ (mem_region_target_one hq))
  have hr : 1 < ‖q.2‖ := hs ▸ hw
  have hnear : ‖q.1 - 3‖ < 1 / 16 := hq.2.2.trans (by linarith [pantsTaper_lt_one q.2])
  have hn : ‖q.1‖ ≤ 4 := by
    have htri := norm_sub_norm_le q.1 (3 : ℂ)
    norm_num at htri
    linarith
  have hread := stationaryReads _ _ (mem_region_target_one hq) hr
  rw [← he] at hread
  obtain ⟨i,t,g,ht,hg,hI⟩ := hread
  have hh := hL i t ht q.1 3 hn (by norm_num)
  rw [inverse_mark_y i t, sub_zero, ← hg, Diffeomorph.symm_apply_apply, hI, hg] at hh
  have hr' : ‖q.1 - 3‖ * ‖q.2‖ ≤ 1 := by
    have hprod := mul_le_mul_of_nonneg_right hq.2.2.le (norm_nonneg q.2)
    have hmul := pantsTaper_mul_norm_sq_le_one q.2
    have hbound := mul_le_mul_of_nonneg_left (le_self_pow₀ hr.le (by norm_num : (2 : ℕ) ≠ 0))
      (pantsTaper_nonneg q.2)
    linarith
  have hC : (L i : ℝ) ≤ C := by exact_mod_cast Finset.le_sup (f := L) (Finset.mem_univ i)
  refine ⟨?_, hh.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))⟩
  rw [hs]
  calc
    ‖q.2‖ * ‖invariant (aEndChart x)‖ ≤ ‖q.2‖ * ((L i : ℝ) * ‖q.1 - 3‖) :=
      mul_le_mul_of_nonneg_left hh (norm_nonneg _)
    _ = (L i : ℝ) * (‖q.1 - 3‖ * ‖q.2‖) := by ring
    _ ≤ (L i : ℝ) * 1 := mul_le_mul_of_nonneg_left hr' (L i).coe_nonneg
    _ ≤ C := by simpa only [mul_one] using hC

/-- The actual overlap of seam three and the stationary y collar has bounded
base modulus in the A end. -/
theorem exists_seamThree_seamOne_base_bound :
    ∃ R : ℝ, ∀ x ∈ range seamThreeBarCollar ∩ range seamOneCollar, ‖filledBase x‖ ≤ R := by
  obtain ⟨C,hC,hb⟩ := seamOne_invariant_bound
  refine ⟨C ^ 2, ?_⟩
  rintro _ ⟨⟨v,rfl⟩, ⟨p,hp⟩⟩
  let x := seamThreeBarCollar v
  let r := ‖filledBase x‖
  let z : ℂ := v.2.1
  have hr : 256 < r := seamThreeBarCollar_base_bound v
  have hr₁ : 1 < r := by linarith
  have h : r * ‖invariant (aEndChart x)‖ ≤ C := by
    change ‖filledBase x‖ * ‖invariant (aEndChart x)‖ ≤ C
    rw [← show seamOneCollar p = x from hp]
    exact (hb p (by rw [hp]; exact hr₁)).1
  have he : invariant (aEndChart x) = 4 * z := congrArg Prod.snd
    (seamThreeBarCollar_coordinates v)
  rw [he, norm_mul] at h
  norm_num at h
  have hz : r * ‖z‖ ≤ C := by nlinarith [mul_nonneg (by linarith : 0 ≤ r) (norm_nonneg z)]
  have hs := (seamThreeBarCollar_radius_bounds v).1
  have hx : x ∈ aEndChart.source := ((mem_seamThreeBarCollar_target _).mp
    (seamThreeBarCollar.map_source (seamThreeBarCollar_source ▸ mem_univ v))).1
  rw [aEndChart_snd_eq_filledBase hx] at hs
  have hτ : (Real.sqrt r)⁻¹ ≤ ‖z‖ ^ 2 := by
    change (Real.sqrt r)⁻¹ < (1 / 16 : ℝ) * ‖z‖ ^ 2 at hs
    linarith [sq_nonneg ‖z‖]
  have hsq := pow_le_pow_left₀ (mul_nonneg (le_of_lt (by linarith : 0 < r)) (norm_nonneg z)) hz 2
  have hhi : (Real.sqrt r)⁻¹ * r ^ 2 ≤ C ^ 2 := calc
    _ ≤ ‖z‖ ^ 2 * r ^ 2 := mul_le_mul_of_nonneg_right hτ (sq_nonneg _)
    _ = (r * ‖z‖) ^ 2 := by ring
    _ ≤ C ^ 2 := hsq
  rw [inv_mul_eq_div, div_le_iff₀ (Real.sqrt_pos.mpr (by linarith : 0 < r))] at hhi
  have hsqrt := Real.sqrt_le_self_iff.mpr (Or.inr hr₁.le)
  exact le_of_mul_le_mul_right (by nlinarith [mul_le_mul_of_nonneg_left hsqrt (sq_nonneg C)])
    (by linarith : 0 < r)

/-- The native overlap of seam three and the stationary y collar is contained
in a compact subset of the filled core. -/
theorem exists_isCompact_seamThree_seamOne :
    ∃ S : Set OSpace, IsCompact S ∧ range seamThreeBarCollar ∩ range seamOneCollar ⊆ S := by
  obtain ⟨R,hR⟩ := exists_seamThree_seamOne_base_bound
  obtain ⟨C,hC,hb⟩ := seamOne_invariant_bound
  let M := max R 256
  let δ := (1 / M) / (C + 1) ^ 2
  have hM : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let Q : Set (ℂ × ℂ) :=
    (Metric.closedBall 3 (1 / 16) \ Metric.ball 3 δ) ×ˢ
      (Metric.closedBall 0 M \ Metric.ball 0 256)
  have hQt : Q ⊆ seamOneChart.target := by
    rw [seamOneChart_target]
    rintro ⟨f,w⟩ ⟨⟨hf, hδ'⟩, ⟨_, hw⟩⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hf
    have hdf : δ ≤ ‖f - 3‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hδ'
    have hbw : 256 ≤ ‖w‖ := by simpa [Metric.mem_ball, dist_zero_right] using hw
    refine ⟨⟨lt_of_lt_of_le hδ hdf, by linarith⟩, ?_, ?_⟩
    · rintro rfl
      norm_num at hbw
    · rintro rfl
      norm_num at hbw
  have hQc : IsCompact Q := ((isCompact_closedBall _ _).diff Metric.isOpen_ball).prod
    ((isCompact_closedBall _ _).diff Metric.isOpen_ball)
  refine ⟨seamOneChart.symm '' Q,
    hQc.image_of_continuousOn (seamOneChart.continuousOn_symm.mono hQt), ?_⟩
  rintro x ⟨⟨v,hv⟩, ⟨p,hp⟩⟩
  let r := ‖filledBase x‖
  let z : ℂ := v.2.1
  let q := seamOneCoord p
  let d := ‖q.1 - 3‖
  have hr : 256 < r := by
    change 256 < ‖filledBase x‖
    rw [← hv]
    exact seamThreeBarCollar_base_bound v
  have hr₁ : 1 < r := by linarith
  have hrM : r ≤ M := (hR x ⟨⟨v,hv⟩, ⟨p,hp⟩⟩).trans (le_max_left _ _)
  have hq : q ∈ seamOneImage := seamOneCoord_mem p
  have hs : filledBase x = q.2 := hp ▸ ((congrArg filledBase
    (seamOneChart_symm_eq_region q hq)).trans (stationaryBase _ _ (mem_region_target_one hq)))
  have hd : d < 1 / 16 := hq.2.2.trans (by linarith [pantsTaper_lt_one q.2])
  have hI : invariant (aEndChart x) = 4 * z := hv ▸ congrArg Prod.snd
    (seamThreeBarCollar_coordinates v)
  have hb' : ‖invariant (aEndChart x)‖ ≤ C * d :=
    hp ▸ (hb p (hp.symm ▸ hr₁)).2
  rw [hI, norm_mul] at hb'
  norm_num at hb'
  have hd0 : 0 ≤ d := norm_nonneg _
  have hz : ‖z‖ ≤ (C + 1) * d := by nlinarith [mul_nonneg hC hd0]
  have hsource : x ∈ aEndChart.source := hv ▸ ((mem_seamThreeBarCollar_target _).mp
    (seamThreeBarCollar.map_source (seamThreeBarCollar_source ▸ mem_univ v))).1
  have ht := (seamThreeBarCollar_radius_bounds v).1
  change (Real.sqrt ‖(aEndChart (seamThreeBarCollar v)).2‖)⁻¹ < (1 / 16 : ℝ) * ‖z‖ ^ 2 at ht
  rw [hv, aEndChart_snd_eq_filledBase hsource] at ht
  have hτ : (Real.sqrt r)⁻¹ ≤ ‖z‖ ^ 2 := by
    change (Real.sqrt r)⁻¹ < (1 / 16 : ℝ) * ‖z‖ ^ 2 at ht
    linarith [sq_nonneg ‖z‖]
  have hsqrt : Real.sqrt r ≤ M := (Real.sqrt_le_self_iff.mpr (.inr hr₁.le)).trans hrM
  have hh : 1 / M ≤ (C + 1) ^ 2 * d := calc
    _ ≤ (Real.sqrt r)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le
        (Real.sqrt_pos.mpr (by linarith : 0 < r)) hsqrt
    _ ≤ ‖z‖ ^ 2 := hτ
    _ ≤ ((C + 1) * d) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz 2
    _ = (C + 1) ^ 2 * d ^ 2 := by rw [mul_pow]
    _ ≤ (C + 1) ^ 2 * d := mul_le_mul_of_nonneg_left
          (by nlinarith [mul_nonneg hd0 (show 0 ≤ 1 - d by linarith)])
          (sq_nonneg _)
  have hgap : δ ≤ d := (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm d] using hh)
  refine ⟨q, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hp⟩
  · simpa only [Metric.mem_closedBall, dist_eq_norm] using hd.le
  · simpa only [Metric.mem_ball, dist_eq_norm, not_lt] using hgap
  · simpa only [Metric.mem_closedBall, dist_zero_right, ← hs] using hrM
  · simpa only [Metric.mem_ball, dist_zero_right, not_lt, ← hs] using hr.le

private theorem twist_norm_bound (c : ℂ) (θ : ℝ) (ρ : ℝ → ℝ) (z : ℂ) :
    ‖twist c θ ρ z‖ ≤ ‖z‖ + 2 * ‖c‖ := by
  have he := normSq_twist_sub c θ ρ z
  simp only [Complex.normSq_eq_norm_sq] at he
  have hs := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he
  linarith [norm_sub_norm_le (twist c θ ρ z) c, norm_sub_le z c]

set_option maxHeartbeats 600000 in
private theorem sectors_norm_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : Fin 3) (t : ℝ), t ∈ clockInterval →
      ∀ g : ℂ, ‖(motions K i).atTime t g‖ ≤ C + ‖g - 1‖ := by
  obtain ⟨ε,R,_,_,_,hfar⟩ := K.germs
  let S := clockInterval ×ˢ Metric.closedBall (1 : ℂ) R
  let F : ℝ × ℂ → ℂ := fun p ↦ K.motion.atTime p.1 p.2
  have hcomp : IsCompact (F '' S) :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).image K.motion.smooth.continuous
  obtain ⟨M,hM⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hcomp.isBounded
  let C := max M 1 + 8
  have hC : 0 ≤ C := by dsimp [C]; linarith [le_max_right M (1 : ℝ)]
  refine ⟨C,hC,fun i t ht g ↦ ?_⟩
  have hK : ‖K.motion.atTime t g‖ ≤ max M 1 + ‖g - 1‖ := by
    by_cases h : R ≤ ‖g - 1‖
    · rw [hfar t g h]
      have htri := norm_add_le (1 : ℂ)
        ((g - 1) * Complex.exp (-((aEndAngle (Real.smoothTransition t) : ℂ) * Complex.I)))
      have hphase : -((aEndAngle (Real.smoothTransition t) : ℂ) * Complex.I) =
          ((-aEndAngle (Real.smoothTransition t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hphase, norm_one, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one] at htri
      rw [hphase]
      linarith [le_max_right M (1 : ℝ)]
    · have hmem : F (t,g) ∈ Metric.closedBall (0 : ℂ) M :=
        hM ⟨(t,g),⟨ht,by
          rw [Metric.mem_closedBall, dist_eq_norm]
          exact (lt_of_not_ge h).le⟩,rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      change ‖K.motion.atTime t g‖ ≤ M at hmem
      linarith [le_max_left M (1 : ℝ), norm_nonneg (g - 1)]
  have hhalf (z : ℂ) : ‖rightHalfTwist z‖ ≤ ‖z‖ + 4 := by
    unfold rightHalfTwist
    have hb := twist_norm_bound 2 Real.pi twistProfile z
    norm_num at hb
    exact hb
  have hfull (z : ℂ) : ‖fullTwist (-1) z‖ ≤ ‖z‖ + 4 := by
    unfold fullTwist
    rw [show (-1 : ℝ) * (2 * Real.pi) = -(2 * Real.pi) by ring]
    have hb := twist_norm_bound 2 (-(2 * Real.pi)) twistProfile z
    norm_num at hb
    exact hb
  have hreturn (z : ℂ) : ‖aEndReturn z‖ ≤ ‖z‖ + 4 := by
    unfold aEndReturn halfTwist
    have hh := twist_norm_bound 0 ((-1 : ℝ) * Real.pi) twistProfile (fullTwist (-1) z)
    simp only [norm_zero, mul_zero, add_zero] at hh
    exact hh.trans (hfull z)
  fin_cases i
  · change ‖(aEndLowerMotion K).atTime t g‖ ≤ _
    rw [aEndLowerMotion_apply]
    linarith [hhalf (K.motion.atTime t g), hfull (rightHalfTwist (K.motion.atTime t g))]
  · change ‖(aEndLeftMotion K).atTime t g‖ ≤ _
    rw [aEndLeftMotion_apply]
    linarith [hhalf (K.motion.atTime t g), hreturn (rightHalfTwist (K.motion.atTime t g))]
  · change ‖rightHalfTwist g‖ ≤ _
    have hg := norm_sub_norm_le g (1 : ℂ)
    rw [norm_one] at hg
    linarith [hhalf g, le_max_right M (1 : ℝ)]

/-- The actual overlap of seam three with the stationary outer fiber collar is
contained in a compact subset of the filled core. -/
theorem exists_isCompact_seamThree_seamTwo :
    ∃ S : Set OSpace, IsCompact S ∧ range seamThreeBarCollar ∩ range seamTwoCollar ⊆ S := by
  obtain ⟨C,hC,hbound⟩ := sectors_norm_bound
  let Q : Set (ℂ × ℂ) :=
    (Metric.closedBall 0 (3 * C + 2) \ Metric.ball 0 16) ×ˢ
      (Metric.closedBall 0 (C + 1) \ Metric.ball 0 256)
  have hQt : Q ⊆ seamTwoChart.target := by
    rw [seamTwoChart_target]
    rintro ⟨f,w⟩ ⟨⟨_,hf⟩, ⟨_,hw⟩⟩
    have hf' : 16 ≤ ‖f‖ := by simpa [Metric.mem_ball, dist_zero_right] using hf
    have hw' : 256 ≤ ‖w‖ := by simpa [Metric.mem_ball, dist_zero_right] using hw
    refine ⟨show 5 < ‖f‖ by linarith, ?_, ?_⟩
    · rintro rfl
      norm_num at hw'
    · rintro rfl
      norm_num at hw'
  have hQc : IsCompact Q := ((isCompact_closedBall _ _).diff Metric.isOpen_ball).prod
    ((isCompact_closedBall _ _).diff Metric.isOpen_ball)
  refine ⟨seamTwoChart.symm '' Q,
    hQc.image_of_continuousOn (seamTwoChart.continuousOn_symm.mono hQt), ?_⟩
  rintro x ⟨⟨v,hv⟩, ⟨p,hp⟩⟩
  let r := ‖filledBase x‖
  let z : ℂ := v.2.1
  let q := seamTwoCoord p
  have hpr : seamTwoChart.symm q = x := by
    change seamTwoChart.symm (seamTwoParam p) = x at hp
    rwa [seamTwoParam_apply] at hp
  have hr : 256 < r := by
    change 256 < ‖filledBase x‖
    rw [← hv]
    exact seamThreeBarCollar_base_bound v
  have hr₁ : 1 < r := by linarith
  have hq : q ∈ seamTwoImage := seamTwoCoord_mem p
  have hreg := mem_region_target_two hq
  have he : x = (stationaryRegionOSpaceChart (stationaryFiberRegion seamTwoFiber)
      (fun w f h ↦ seamTwoFiber_fixed w f h)).symm q :=
    hpr.symm.trans (seamTwoChart_symm_eq_region q hq)
  have hs : filledBase x = q.2 :=
    (congrArg filledBase he).trans (stationaryBase _ _ hreg)
  have hqbase : ‖q.2‖ = r := (congrArg norm hs).symm
  have hlarge : 16 * r ^ 2 < ‖q.1‖ := by
    have hmul := pantsTaper_mul_norm_sq_le_one q.2
    rw [hqbase] at hmul
    calc
      16 * r ^ 2 < (pantsTaper q.2 * ‖q.1‖) * r ^ 2 :=
        mul_lt_mul_of_pos_right hq.2 (sq_pos_of_pos (by linarith))
      _ = (pantsTaper q.2 * r ^ 2) * ‖q.1‖ := by ring
      _ ≤ ‖q.1‖ := by simpa using mul_le_mul_of_nonneg_right hmul (norm_nonneg q.1)
  have hread := stationaryReads _ _ hreg (hqbase ▸ hr₁)
  rw [← he] at hread
  obtain ⟨i,t,g,ht,hg,hI⟩ := hread
  have hfg := hbound i t ht g
  rw [hg] at hfg
  have hI' : invariant (aEndChart x) = 4 * z := hv ▸ congrArg Prod.snd
    (seamThreeBarCollar_coordinates v)
  have hgz : ‖g - 1‖ ^ 2 = 4 * ‖z‖ := by
    rw [← norm_pow, hI, hI', norm_mul]
    norm_num
  have hsource : x ∈ aEndChart.source := hv ▸ ((mem_seamThreeBarCollar_target _).mp
    (seamThreeBarCollar.map_source (seamThreeBarCollar_source ▸ mem_univ v))).1
  have hτ := (seamThreeBarCollar_radius_bounds v).2.2
  change (Real.sqrt ‖(aEndChart (seamThreeBarCollar v)).2‖)⁻¹ * ‖z‖ ^ 2 < 1 / 16 at hτ
  rw [hv, aEndChart_snd_eq_filledBase hsource, ← div_eq_inv_mul,
    div_lt_iff₀ (Real.sqrt_pos.mpr (by linarith : 0 < r))] at hτ
  have hzr : ‖z‖ ≤ r := by
    have hsqrt := Real.sqrt_le_self_iff.mpr (.inr hr₁.le)
    nlinarith [sq_nonneg (‖z‖ - r), sq_nonneg (r - 1), norm_nonneg z]
  have hgr : ‖g - 1‖ ≤ 2 * r := by
    nlinarith [sq_nonneg (‖g - 1‖ - 2 * r), sq_nonneg (r - 1)]
  have hrC : r ≤ C + 1 := by
    nlinarith [sq_nonneg (r - 1)]
  have hfhi : ‖q.1‖ ≤ 3 * C + 2 := by linarith
  have hflo : 16 ≤ ‖q.1‖ := by nlinarith [sq_nonneg (r - 1)]
  refine ⟨q, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hpr⟩
  · simpa only [Metric.mem_closedBall, dist_zero_right] using hfhi
  · simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hflo
  · simpa only [Metric.mem_closedBall, dist_zero_right, hqbase] using hrC
  · simpa only [Metric.mem_ball, dist_zero_right, not_lt, hqbase] using hr.le

end ExoticS4.KnotBar
