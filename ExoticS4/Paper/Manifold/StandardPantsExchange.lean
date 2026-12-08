import ExoticS4.Paper.Manifold.GenusTwoSurface
import ExoticS4.Paper.Manifold.Twist

/-!
# Reversing the finite cuffs of the standard genus-two surface

A half-turn around the midpoint has constant angle throughout both finite
overlap disks and vanishes on the exterior overlap. Consequently the two
finite pairs of ends can be exchanged on the compact glued surface while
its full exterior cylinder stays fixed (X l.652–656).
-/

open Set Topology

noncomputable section
namespace ExoticS4.KnotBar.StandardMarking

private def turn : ℂ ≃ₜ ℂ where
  toFun := twist (1/2) Real.pi (profile (5/6) 1)
  invFun := twist (1/2) (-Real.pi) (profile (5/6) 1)
  left_inv := twist_neg_twist _ _ _
  right_inv := twist_twist_neg _ _ _
  continuous_toFun := (contDiff_twist _ _ (contDiff_profile _ _)).continuous
  continuous_invFun := (contDiff_twist _ _ (contDiff_profile _ _)).continuous

private def OnEnds (f : ℂ ≃ₜ ℂ) : Prop :=
  (∀ z : ℂ, ‖z-1/2‖ ≤ 5/6 → f z = 1-z) ∧ (∀ z : ℂ, 3/2 ≤ ‖z‖ → f z = z)

private theorem turn_ends : OnEnds turn := by
  constructor
  · intro z hz
    change twist _ _ _ _ = _
    rw [twist_of_le _ _ (by norm_num : (5/6:ℝ)^2 < 1^2)
      (by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg (z-1/2)]),Complex.exp_pi_mul_I]
    ring
  · intro z hz
    have h := norm_add_le (z-1/2) (1/2:ℂ)
    norm_num [Complex.norm_real] at h
    apply twist_of_ge _ _ (by norm_num : (5/6:ℝ)^2 < 1^2)
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (z-1/2)]

private theorem ends_symm {f : ℂ ≃ₜ ℂ} (h : OnEnds f) : OnEnds f.symm := by
  refine ⟨fun z hz ↦ f.symm_apply_eq.mpr ?_,fun z hz ↦ f.symm_apply_eq.mpr (h.2 z hz).symm⟩
  rw [h.1 (1-z) (by rwa [show 1-z-1/2 = -(z-1/2) from by ring,norm_neg])]
  ring

private def plane {f : ℂ ≃ₜ ℂ} (h : OnEnds f) (z : planarPants) : planarPants :=
  ⟨f z,by
    have h₀ : f 0 = 1 := by simpa using h.1 0 (by norm_num [Complex.norm_real])
    have h₁ : f 1 = 0 := by simpa using h.1 1 (by norm_num [Complex.norm_real])
    exact ⟨fun he ↦ z.property.2 (f.injective (he.trans h₁.symm)),
      fun he ↦ z.property.1 (f.injective (he.trans h₀.symm))⟩⟩

private def cylinder (j : Fin 3) (q : Circle × ℝ) : Circle × ℝ :=
  if j = 2 then q else (-q.1⁻¹,-q.2)

private theorem cylinder_twice (j : Fin 3) (q : Circle × ℝ) :
    cylinder j (cylinder j q) = q := by
  by_cases hj : j = 2 <;> simp [cylinder,hj]

private theorem on_left {z : ℂ} (h : ‖z‖ < 1/3) : ‖z-1/2‖ ≤ 5/6 := by
  have hl := norm_sub_le z (1/2:ℂ)
  norm_num [Complex.norm_real] at hl
  linarith

private theorem on_right {z : ℂ} (h : ‖z-1‖ < 1/3) : ‖z-1/2‖ ≤ 5/6 := by
  have hl := norm_add_le (z-1) (1/2:ℂ)
  rw [show z-1+1/2=z-1/2 from by ring] at hl
  norm_num [Complex.norm_real] at hl
  linarith

private theorem overlap {f : ℂ ≃ₜ ℂ} (hf : OnEnds f) (j : Fin 3) (q : Circle × ℝ)
    (i : Fin 2) (z : planarPants) (h : cuffInclusion j q = pantsInclusion i z) :
    cuffInclusion j (cylinder j q) = pantsInclusion i (plane hf z) := by
  obtain ⟨r,rfl,hr⟩ := (cuffInclusion_eq_pantsInclusion ..).mp h
  have hd : endCoord r z ∈ endDisk := hr ▸ cuffDisk_mem_endDisk _
    ((cuffDisk_ne_zero_iff _).mp (hr ▸ endCoord_ne_zero _ z.property))
  have hi : i.castSucc ≠ (2:Fin 3) := by fin_cases i <;> decide
  apply (cuffInclusion_eq_pantsInclusion ..).mpr
  fin_cases r
  · refine ⟨1,rfl,?_⟩
    change cuffDisk (legFlip true (cylinder i.castSucc q)) = f z - 1
    change cuffDisk (legFlip false q) = z.val at hr
    rw [hf.1 z (on_left hd.2)]
    rw [← hr]
    simp [cylinder,hi,legFlip,cuffAngleFlip,cuffFlip,cuffDisk]
  · refine ⟨0,rfl,?_⟩
    change cuffDisk (legFlip false (cylinder i.castSucc q)) = f z
    change cuffDisk (legFlip true q) = z.val-1 at hr
    rw [hf.1 _ (on_right hd.2),show 1-z.val = -(z.val-1) from by ring,← hr]
    simp [cylinder,hi,legFlip,cuffAngleFlip,cuffFlip,cuffDisk]
  · refine ⟨2,rfl,?_⟩
    have hout : (3/2:ℝ) ≤ ‖(z:ℂ)‖ := by
      have hd' : ‖(2*(z:ℂ))⁻¹‖ < 1/3 := hd.2
      have hpos := norm_pos_iff.mpr z.property.1
      rw [norm_outerCoord,← one_div,one_div_lt (by positivity : 0 < 2*‖(z:ℂ)‖) (by norm_num)] at hd'
      linarith
    simpa [cylinder,pantsLegCuff,plane,hf.2 z hout] using hr

private def map {f : ℂ ≃ₜ ℂ} (h : OnEnds f) : MarkedSurface → MarkedSurface :=
  OpenGlue.lift (fun x : CuffPieces ↦ cuffInclusion x.1 (cylinder x.1 x.2))
    (fun z : PantsPieces ↦ pantsInclusion z.1 (plane h z.2)) (fun x hx ↦
      (overlap h x.1 x.2 _ _ (OpenGlue.inl_eq_inr hx)).symm)

private theorem cont_map {f : ℂ ≃ₜ ℂ} (h : OnEnds f) : Continuous (map h) := by
  apply OpenGlue.continuous_lift
  · apply continuous_sigma
    intro j
    apply (isOpenEmbedding_cuffInclusion j).continuous.comp
    by_cases hj : j=2
    · simp only [cylinder,ite_eq_left hj]
      fun_prop
    · simp only [cylinder,ite_eq_right hj]
      exact continuous_fst.inv.neg.prodMk continuous_snd.neg
  · exact continuous_sigma fun i ↦ (isOpenEmbedding_pantsInclusion i).continuous.comp
      ((f.continuous.comp continuous_subtypeVal).subtype_mk _)

private theorem map_cancel {f g : ℂ ≃ₜ ℂ} (hf : OnEnds f) (hg : OnEnds g)
    (he : Function.LeftInverse g f) : Function.LeftInverse (map hg) (map hf) := by
  intro x
  obtain ⟨⟨j,q⟩ | ⟨i,z⟩,rfl⟩ := OpenGlue.mk_surjective (e := markingGlue) x
  · exact congrArg (cuffInclusion j) (cylinder_twice ..)
  · exact congrArg (pantsInclusion i) (Subtype.ext (he z))

/-- The exchange of the two finite ends in both pants, fixing the exterior cylinder. -/
def pantsExchange : MarkedSurface ≃ₜ MarkedSurface where
  toFun := map turn_ends
  invFun := map (ends_symm turn_ends)
  left_inv := map_cancel _ _ turn.symm_apply_apply
  right_inv := map_cancel _ _ turn.apply_symm_apply
  continuous_toFun := cont_map _
  continuous_invFun := cont_map _

theorem pantsExchange_self (i : Fin 2) (w : Circle) (t : ℝ) :
    pantsExchange (cuffInclusion i.castSucc (w,t)) = cuffInclusion i.castSucc (-w⁻¹,-t) := by
  change cuffInclusion _ (cylinder i.castSucc (w,t)) = _
  simp [cylinder,show i.castSucc ≠ (2:Fin 3) from by fin_cases i <;> decide]

theorem pantsExchange_external (x : Circle × ℝ) :
    pantsExchange (cuffInclusion 2 x) = cuffInclusion 2 x := rfl

end ExoticS4.KnotBar.StandardMarking
