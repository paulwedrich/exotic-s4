import ExoticS4.Paper.Manifold.SatelliteStrictStandardCuffs
import ExoticS4.Paper.Manifold.SatelliteIntrinsicSelfCollars

/-!
# A based topological marking on the intrinsic compact satellite bar boundary

Under the physical drilling map the three standard parametrizations are the
original physical ones. At the preferred longitude, the external cuff gives
the meridian commutator with the inverse preferred longitude (X l.864–883).
-/

open Set Topology
open scoped unitInterval Manifold commutatorElement

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.BarAtlas
open DrilledTube SeparatingSlit CornerRounding CutPants StandardMarking OneHoleContour

/-- The actual intrinsic compact bar boundary has a global topological genus-two
marking with its three parametrized central circles pointwise prescribed. -/
theorem exists_strictIntrinsicCuffs (p : ℕ) (hp : Odd p) (n : ℤ) (s : I) :
    ∃ H : MarkedSurface ≃ₜ (𝓡∂ 3).boundary (Bar p hp),
      (∀ r w, physicalBar p hp (H (markedCuff r w)).val = (threeCuffs p hp n s r w).val) ∧
      ∀ t : I, physicalBar p hp (H (markedCuff 2 (TauCeti.unitToCircle t))).val =
        (roundedPerimeter p hp n s t).val := by
  obtain ⟨H,hc,ht⟩ := exists_strictStandardCuffs p hp n s
  let B := physicalBoundary p hp
  have hb (x : boundaryFaces p hp) : physicalBar p hp (B.symm x).val = x.val :=
    congrArg Subtype.val (B.apply_symm_apply x)
  exact ⟨H.trans B.symm,fun r w ↦ (hb _).trans (congrArg Subtype.val (hc r w)),
    fun t ↦ (hb _).trans (congrArg Subtype.val (ht t))⟩

/-- In the same global marking the original low-end basing path reads the
preferred meridian–longitude commutator on the standard exterior cuff. -/
theorem exists_intrinsicMarking_preferred_commutator (p : ℕ) (hp : Odd p) :
    ∃ H : MarkedSurface ≃ₜ (𝓡∂ 3).boundary (Bar p hp),
      (∀ r w, physicalBar p hp (H (markedCuff r w)).val = (threeCuffs p hp longitudeWinding 1 r w).val) ∧
      ∃ P : Path (endPantsOnBoundary p hp 0 (Or.inl rfl) (loop upperCut))
          (endPantsOnBoundary p hp 0 (Or.inl rfl) (loop upperCut)),
        (∀ t : I, physicalBar p hp (H (markedCuff 2 (TauCeti.unitToCircle t))).val = (P t).val) ∧
        PathGroup.map (ContinuousMap.subtypeVal _) _
          (PathGroup.conjPath (perimeterAccess p hp) (pathClass P)) =
          ⁅endWord p hp 0 innerMeridianOne,
            (pathClass (peripheralLoop p hp (closingLoop longitudeWinding)))⁻¹⁆ := by
  obtain ⟨H,hc,he⟩ := exists_strictIntrinsicCuffs p hp longitudeWinding 1
  exact ⟨H,hc,roundedPerimeter p hp longitudeWinding 1,he,roundedPerimeter_preferred_commutator p hp⟩

end ExoticS4.KnotBar.Satellite.MarkedSatellite.BarAtlas
