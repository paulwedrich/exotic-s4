import ExoticS4.Paper.Manifold.SatelliteSmoothExternalCollar
import ExoticS4.Paper.Manifold.SatelliteCanonicalSelfLegs

/-!
# Three smooth marked annuli in the intrinsic satellite boundary

The two self annuli retain the native meridian argument and real height. The
external annulus lies in the rounded physical sector, so the three smooth
charts have disjoint images.
-/

open TauCeti Set Topology TopologicalSpace Manifold Function
open scoped unitInterval Manifold ContDiff ContinuousMap

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.BarAtlas
open CutPants CornerRounding DrilledTube SeparatingSlit

private def heightDiffeomorph (k : ℝ) (hk : 0 < k) : ℝ ≃ₘ⟮𝓘(ℝ),𝓘(ℝ)⟯ selfHeights where
  toEquiv := (selfHeightHomeomorph k hk).toEquiv
  contMDiff_toFun := (TauCeti.ContMDiff.subtypeVal_comp_iff selfHeights _).mp
    (selfHeight_smooth k hk).contMDiff
  contMDiff_invFun := (selfHeight_symm_smooth k).contMDiffOn.comp_contMDiff
    contMDiff_subtypeVal Subtype.property

/-- Smooth intrinsic chart in the real height of either original physical self collar. -/
def realSelfDiffeomorph (p : ℕ) (hp : Odd p) (n : ℤ) (b : Bool) (k : ℝ) (hk : 0 < k) :
    (Circle × ℝ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ),𝓡 2⟯ intrinsicBand p hp n b :=
  ((Diffeomorph.refl (𝓡 1) Circle ∞).prodCongr (heightDiffeomorph k hk)).trans
    (selfBandDiffeomorph p hp n b)

/-- Changing to real height preserves every point of the physical self collar. -/
theorem realSelfDiffeomorph_physical (p : ℕ) (hp : Odd p) (n : ℤ)
    (b : Bool) (k : ℝ) (hk : 0 < k) (v : Circle × ℝ) :
    physicalBoundary p hp (realSelfDiffeomorph p hp n b k hk v).val =
      realSelfCollar p hp n b k hk v :=
  selfBandDiffeomorph_physical p hp n b _

private theorem cuff_subset_sector (p : ℕ) (hp : Odd p) (n : ℤ) :
    smoothCuffSet p hp n ⊆ physicalBoundary p hp ⁻¹' (roundedSectorCollar p hp n 1).target := by
  rintro x ⟨z,hz⟩
  have he : physicalBoundary p hp x = roundedSectorCollar p hp n 1 (z,0) :=
    Subtype.ext (hz.symm.trans (roundedSectorCollar_zero p hp n 1 z).symm)
  change physicalBoundary p hp x ∈ (roundedSectorCollar p hp n 1).target
  rw [he]
  exact (roundedSectorCollar p hp n 1).map_source (by simp)

/-- The three simultaneous intrinsic charts extend the prescribed external
parametrization and agree at every real height with the two native self collars. -/
theorem exists_three_smooth_collars_of_range (p : ℕ) (hp : Odd p) (n : ℤ)
    (k : Bool → ℝ) (hk : ∀ b, 0 < k b)
    (f : C(Circle,(𝓡∂ 3).boundary (Bar p hp)))
    (hs : IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f) (hr : range f = smoothCuffSet p hp n) :
    ∃ (U : Fin 3 → Opens ((𝓡∂ 3).boundary (Bar p hp)))
      (c : ∀ i, (Circle × ℝ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ),𝓡 2⟯ U i),
      (Pairwise fun i j ↦ Disjoint (U i : Set ((𝓡∂ 3).boundary (Bar p hp))) (U j : Set _)) ∧
      (∀ i, (U i : Set _) ⊆ physicalBoundary p hp ⁻¹' (threeCollars p hp n 1 k hk i).target) ∧
      (∀ (b : Bool) v, physicalBoundary p hp (c (if b then 1 else 0) v).val =
        realSelfCollar p hp n b (k b) (hk b) v) ∧
      (∀ z, (c 2 (z,0)).val = f z) ∧
      ∀ z t, ((physicalAmbient p hp n 1).symm (physicalBoundary p hp (c 2 (z,t)).val) ∈
          strandRegion p hp n true ↔ 0 < t) ∧
        ((physicalAmbient p hp n 1).symm (physicalBoundary p hp (c 2 (z,t)).val) ∈
          strandRegion p hp n false ↔ t < 0) := by
  let O := physicalBoundary p hp ⁻¹' (roundedSectorCollar p hp n 1).target
  have hO : IsOpen O := (roundedSectorCollar p hp n 1).open_target.preimage (physicalBoundary p hp).continuous
  obtain ⟨W,d,hW,-,hd,hside⟩ := exists_smooth_externalCollar_with_sides_of_range
    p hp n f hs hr hO (cuff_subset_sector p hp n)
  let U : Fin 3 → Opens ((𝓡∂ 3).boundary (Bar p hp)) :=
    ![intrinsicBand p hp n false, intrinsicBand p hp n true, W]
  let c : ∀ i, (Circle × ℝ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ),𝓡 2⟯ U i :=
    Fin.cons (realSelfDiffeomorph p hp n false _ (hk false))
      (Fin.cons (realSelfDiffeomorph p hp n true _ (hk true)) (Fin.cons d (fun i ↦ i.elim0)))
  have hsub (i : Fin 3) : (U i : Set _) ⊆ physicalBoundary p hp ⁻¹' (threeCollars p hp n 1 k hk i).target := by
    fin_cases i
    · change _ ⊆ physicalBoundary p hp ⁻¹' (realSelfCollar p hp n false _ _).target
      rw [realSelfCollar_target]; rfl
    · change _ ⊆ physicalBoundary p hp ⁻¹' (realSelfCollar p hp n true _ _).target
      rw [realSelfCollar_target]; rfl
    · exact hW
  refine ⟨U,c,?_,hsub,?_,hd,hside⟩
  · intro i j hij
    exact ((threeCollars_disjoint p hp n 1 k hk hij).preimage _).mono (hsub i) (hsub j)
  · intro b v
    cases b <;> exact realSelfDiffeomorph_physical p hp n _ _ _ v

open OneHoleContour
open scoped commutatorElement

/-- At the preferred winding the three disjoint full-source smooth annuli carry
the four prescribed finite legs of the marked pants and the based external
meridian-commutator. -/
theorem exists_three_marked_smooth_annuli (p : ℕ) (hp : Odd p) :
    ∃ (k : Bool → ℝ) (hk : ∀ b, 0 < k b)
      (E : Bool → (ℂ ≃ₘ⟮𝓘(ℝ,ℂ),𝓘(ℝ,ℂ)⟯ ℂ))
      (a : Fin 3 → PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2)
        (Circle × ℝ) ((𝓡∂ 3).boundary (Bar p hp)) ∞)
      (q : Path (endPantsOnBoundary p hp 0 (Or.inl rfl) (loop upperCut))
                (endPantsOnBoundary p hp 0 (Or.inl rfl) (loop upperCut))),
      (∀ i, (a i).source = univ) ∧ (Pairwise fun i j ↦ Disjoint (a i).target (a j).target) ∧
      (∀ (i : Fin 2) v, physicalBoundary p hp (a i.castSucc v) =
        markingCollars p hp longitudeWinding 1 k hk i.castSucc v) ∧
      (∀ (i : Fin 2) (r : Fin 3), r ≠ 2 → ∀ t : I,
        (normalizedChart p hp longitudeWinding 1 (decide (i = 1)) (E (decide (i = 1)))).symm (PantsShear.legLoop r t) =
          physicalBoundary p hp (a (pantsLegCuff i r)
            ((if pantsLegReversed i r then Circle.expLoop.symm t else Circle.expLoop t),pantsLegHeight i r))) ∧
      range (fun z : Circle ↦ a 2 (z,0)) = smoothCuffSet p hp longitudeWinding ∧
      (∀ t, (q t).val = physicalBar p hp (a 2 (unitToCircle t,0)).val) ∧
      PathGroup.map (ContinuousMap.subtypeVal _) _
        (PathGroup.conjPath (perimeterAccess p hp) (pathClass q)) =
        ⁅endWord p hp 0 innerMeridianOne,
          (pathClass (peripheralLoop p hp (closingLoop longitudeWinding)))⁻¹⁆ := by
  obtain ⟨k,hk,E,-,hfinite⟩ := exists_canonicalSelfLegs p hp longitudeWinding
  obtain ⟨f,q,hs,hr,hq,hword⟩ := exists_smoothParam_preferred_commutator p hp
  obtain ⟨U,c,hdis,-,hself,hzero,-⟩ :=
    exists_three_smooth_collars_of_range p hp longitudeWinding k hk f hs hr
  let reparam (i : Fin 3) : (Circle × ℝ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ),(𝓡 1).prod 𝓘(ℝ)⟯ (Circle × ℝ) :=
    if i = 2 then Diffeomorph.refl _ _ ∞ else (Diffeomorph.refl (𝓡 1) Circle ∞).prodCongr
      (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).toDiffeomorph
  let a (i : Fin 3) := ((reparam i).trans (c i)).toPartialDiffeomorph.trans
    (PartialDiffeomorph.subtypeVal (𝓡 2) ∞ (U i) ⟨c i (1,0)⟩)
  have ht (i : Fin 3) : (a i).target = (U i : Set _) := by
    change (PartialDiffeomorph.subtypeVal (𝓡 2) ∞ (U i) _).target ∩ _ ⁻¹' univ = _
    simp
  have hsp (i : Fin 2) (v : Circle × ℝ) : physicalBoundary p hp (a i.castSucc v) =
      markingCollars p hp longitudeWinding 1 k hk i.castSucc v := by
    rcases v with ⟨w,t⟩
    rw [markingCollars_self]
    fin_cases i
    · exact hself false (w,-t)
    · exact hself true (w,-t)
  refine ⟨k,hk,E,a,q,?_,?_,hsp,?_,?_,?_,hword⟩
  · intro i
    change univ ∩ _ ⁻¹' (PartialDiffeomorph.subtypeVal (𝓡 2) ∞ (U i) _).source = univ
    simp
  · intro i j hij
    rw [ht,ht]
    exact hdis hij
  · intro i r hl t
    rw [hfinite 1 i r hl t, pantsLegCuff, ite_eq_right hl]
    exact (hsp i _).symm
  · exact (congrArg range (funext hzero)).trans hr
  · intro t
    exact (hq t).trans (congrArg (fun x : (𝓡∂ 3).boundary (Bar p hp) ↦ physicalBar p hp x.val)
      (hzero (unitToCircle t)).symm)

end ExoticS4.KnotBar.Satellite.MarkedSatellite.BarAtlas
