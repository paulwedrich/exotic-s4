import ExoticS4.Paper.Manifold.SatelliteSmoothStandardMarking
import ExoticS4.Paper.Manifold.SatelliteIntrinsicThreeCollars

/-!
# The global marked satellite boundary and its three disjoint smooth annuli

The same global topological comparison carries the three standard cuff curves
pointwise to the smooth central parametrizations of the actual annuli, including
all four finite pants levels and the based exterior commutator (X l.864–883).
-/

open Set Topology TauCeti Manifold
open scoped unitInterval Manifold ContDiff commutatorElement

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.BarAtlas
open DrilledTube SeparatingSlit CornerRounding CutPants StandardMarking OneHoleContour

/-- The three smooth disjoint annuli, their four finite leg equations and the
preferred based commutator all use the same pointwise central parametrizations
as one global homeomorphism of the compact intrinsic boundary. -/
theorem exists_globalMarking_threeSmoothAnnuli (p : ℕ) (hp : Odd p) :
    ∃ (H : MarkedSurface ≃ₜ (𝓡∂ 3).boundary (Bar p hp)) (k : Bool → ℝ) (hk : ∀ b, 0 < k b)
      (E : Bool → (ℂ ≃ₘ⟮𝓘(ℝ,ℂ),𝓘(ℝ,ℂ)⟯ ℂ))
      (a : Fin 3 → PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2)
        (Circle × ℝ) ((𝓡∂ 3).boundary (Bar p hp)) ∞)
      (q : Path (endPantsOnBoundary p hp 0 (Or.inl rfl) (loop upperCut))
                (endPantsOnBoundary p hp 0 (Or.inl rfl) (loop upperCut))),
      (∀ r w, H (markedCuff r w) = a r (w,0)) ∧ (∀ i, (a i).source = univ) ∧ (Pairwise fun i j ↦ Disjoint (a i).target (a j).target) ∧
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
  obtain ⟨k,hk,E,a,q,hs,hd,hself,hlegs,hr,hq,hword⟩ := exists_three_marked_smooth_annuli p hp
  let A := (a 2).toOpenPartialHomeomorph
  have ha : A.source = univ := hs 2
  have he := A.isOpenEmbedding ha
  let f : C(Circle,(𝓡∂ 3).boundary (Bar p hp)) :=
    ⟨fun z ↦ A (z,0),he.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hf : Function.Injective f := fun _ _ h ↦ congrArg Prod.fst (he.injective h)
  obtain ⟨H,hS,hX⟩ := exists_intrinsicMarking_withExternal p hp longitudeWinding f hf hr
  refine ⟨H,k,hk,E,a,q,?_,hs,hd,hself,hlegs,hr,hq,hword⟩
  intro r w
  have h (i : Fin 2) : H (markedCuff i.castSucc w) = a i.castSucc (w,0) := by
    apply (physicalBoundary p hp).injective
    apply Subtype.ext
    exact (hS i w).trans (congrArg Subtype.val ((hself i (w,0)).trans (markingCollars_zero p hp longitudeWinding 1 k hk i.castSucc w))).symm
  fin_cases r
  · exact h 0
  · exact h 1
  · exact hX w

end ExoticS4.KnotBar.Satellite.MarkedSatellite.BarAtlas
