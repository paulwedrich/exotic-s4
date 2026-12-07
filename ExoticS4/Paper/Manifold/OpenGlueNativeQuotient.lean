import ExoticS4.Lib.HomotopySphere.VanKampen.Functoriality
import ExoticS4.Lib.HomotopySphere.VanKampen.StableLetterQuotient
import ExoticS4.Paper.Manifold.OpenGlueStarCover

/-!
# The free quotient of a based open gluing

A quotient of the original left piece extends across one attachment whenever
the based overlap groups die in it. The new free letters are the connecting
paths returning along the preferred connector (X l.718–732, 816–855).
-/

set_option autoImplicit false

noncomputable section

open Set Topology
open OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen

namespace ExoticS4.OpenGlue

universe u

variable {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {e : OpenPartialHomeomorph M N} {κ α : Type*}

/-- Loop map of the native left inclusion, based at its original point. -/
def leftLoops (e : OpenPartialHomeomorph M N) (x : M) :=
  mapLoops (⟨inl e, continuous_inl⟩ : C(M, OpenGlue e)) x

/-- Loop map of the native right inclusion, based along a path from the left piece. -/
def rightLoops (e : OpenPartialHomeomorph M N) {x : M} {y : N} (k : Arrow (inl e x) (inr e y)) :=
  mapBasedLoops (⟨inr e, continuous_inr⟩ : C(N, OpenGlue e)) k

/-- The native overlap group is based in the left piece using its specified tail. -/
def regionLoops (s : Set M) {x : M} (p : s) (a : Path x p.val) :=
  mapBasedLoops (into s) (Path.Homotopic.Quotient.mk a)

/-- The relations in native loops consist of the old kernel in the left piece
and the entire right group transported along the preferred connector. -/
def nativeVertexRelations {x : M} {y : N} (q : Loops M x →* FreeGroup α)
    (k : Arrow (inl e x) (inr e y)) : Subgroup (Loops (OpenGlue e) (inl e x)) :=
  Subgroup.normalClosure (leftLoops e x '' (q.ker : Set _) ∪ range (rightLoops e k))

/-- Every preferred-basing right loop belongs to the subgroup killed at this step. -/
theorem rightLoops_mem_nativeVertexRelations {x : M} {y : N} (q : Loops M x →* FreeGroup α)
    (k : Arrow (inl e x) (inr e y)) (w : Loops N y) :
    rightLoops e k w ∈ nativeVertexRelations q k :=
  Subgroup.subset_normalClosure (.inr (mem_range_self w))

/-- A homomorphism killing the two indicated groups kills the native vertex relations. -/
theorem nativeVertexRelations_le_ker {x : M} {y : N} (q : Loops M x →* FreeGroup α)
    (k : Arrow (inl e x) (inr e y)) {G : Type*} [Group G]
    (φ : Loops (OpenGlue e) (inl e x) →* G)
    (hl : q.ker ≤ (φ.comp (leftLoops e x)).ker) (hr : φ.comp (rightLoops e k) = 1) :
    nativeVertexRelations q k ≤ φ.ker := by
  apply Subgroup.normalClosure_le_normal
  rintro _ (⟨z, hz, rfl⟩ | ⟨z, rfl⟩)
  · exact hl hz
  · exact DFunLike.congr_fun hr z

variable (C : OverlapComponents e κ) [PathConnectedSpace M] [PathConnectedSpace N]
  (x : M) (y : N) (p : ∀ j, C.regions j) (pref : κ)
  (a : ∀ j, Path x (p j)) (b : ∀ j, Path y (e (p j)))

local notation "P" => starCover C x y p pref a b

private abbrev leftEquiv := (isOpenEmbedding_inl (e := e)).isEmbedding.toHomeomorph
private abbrev rightEquiv := (isOpenEmbedding_inr (e := e)).isEmbedding.toHomeomorph
private abbrev regionEquiv (j : κ) :=
  (isOpenEmbedding_inl (e := e)).isEmbedding.homeomorphImage (C.regions j)

private theorem fromU_native :
    (P).fromU.comp (groupIso (leftEquiv (e := e)) x).toMonoidHom = leftLoops e x :=
  based_comp_mapLoops (continuousMapOfHomeomorph (leftEquiv (e := e))) (into (range (inl e)))
    (.refl (inl e x))

private theorem fromV_native :
    ((P).fromV ()).comp (groupIso (rightEquiv (e := e)) y).toMonoidHom =
      rightLoops e ((P).connectingPath () pref) :=
  based_comp_mapLoops (continuousMapOfHomeomorph (rightEquiv (e := e))) (into (range (inr e)))
    ((P).connectingPath () pref)

private theorem left_native (j : κ) :
    ((P).left () j).comp (groupIso (regionEquiv C j) (p j)).toMonoidHom =
      (groupIso (leftEquiv (e := e)) x).toMonoidHom.comp (regionLoops (C.regions j) (p j) (a j)) := by
  exact (based_comp_mapLoops (continuousMapOfHomeomorph (regionEquiv C j)) ((P).leftInclusion () j)
    ((P).leftPath () j)).trans <| (mapLoops_comp_based (into (C.regions j))
      (continuousMapOfHomeomorph (leftEquiv (e := e))) (.mk (a j))).symm

private theorem vertexRelations_eq_native (q : Loops M x →* FreeGroup α) :
    (P).vertexRelations (q.comp (groupIso (leftEquiv (e := e)) x).symm.toMonoidHom) =
      nativeVertexRelations q ((P).connectingPath () pref) := by
  let l := groupIso (leftEquiv (e := e)) x
  let r := groupIso (rightEquiv (e := e)) y
  have hl (z : Loops M x) : (P).fromU (l z) = leftLoops e x z :=
    DFunLike.congr_fun (fromU_native C x y p pref a b) z
  have hr (z : Loops N y) : (P).fromV () (r z) = rightLoops e ((P).connectingPath () pref) z :=
    DFunLike.congr_fun (fromV_native C x y p pref a b) z
  apply congrArg Subgroup.normalClosure
  apply congrArg₂ (fun s t : Set (Loops (OpenGlue e) (inl e x)) ↦ s ∪ t)
  · ext g
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨l.symm z, hz, (hl _).symm.trans (congrArg (P).fromU (l.apply_symm_apply z))⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨l z, ?_, hl z⟩
      change q (l.symm (l z)) = 1
      rwa [l.symm_apply_apply]
  · ext g
    constructor
    · intro hg
      obtain ⟨⟨⟩, z, rfl⟩ := mem_iUnion.mp hg
      exact ⟨r.symm z, (hr _).symm.trans (congrArg ((P).fromV ()) (r.apply_symm_apply z))⟩
    · rintro ⟨z, rfl⟩
      exact mem_iUnion.mpr ⟨(), r z, hr z⟩

/-- Adjoining the right piece extends a free quotient of the native left group
which kills all based overlap loops. Its precise kernel is the normal closure
of the old kernel and the preferred-basing right loops. The new generators
are the paths out on the nonpreferred edges and back on the preferred edge. -/
theorem exists_freeQuotient (q : Loops M x →* FreeGroup α) (hq : Function.Surjective q)
    (hoverlap : ∀ j z, q (regionLoops (C.regions j) (p j) (a j) z) = 1) :
    ∃ F : Loops (OpenGlue e) (inl e x) →* FreeGroup (α ⊕ {j : κ // j ≠ pref}),
      Function.Surjective F ∧ F.ker = nativeVertexRelations q ((P).connectingPath () pref) ∧
      (∀ z, F (leftLoops e x z) = FreeGroup.map Sum.inl (q z)) ∧
      ∀ j (hj : j ≠ pref), F (toLoop ((P).connectingPath () j ▷ ((P).connectingPath () pref).symm)) =
        FreeGroup.of (Sum.inr ⟨j, hj⟩) := by
  let l := groupIso (leftEquiv (e := e)) x
  let q' : (P).CenterGroup →* FreeGroup α := q.comp l.symm.toMonoidHom
  have hover (i : Unit) (j : κ) (z : (P).OverlapGroup i j) : q' ((P).left i j z) = 1 := by
    cases i
    obtain ⟨w, rfl⟩ := (groupIso (regionEquiv C j) (p j)).surjective z
    have hl := DFunLike.congr_fun (left_native C x y p pref a b j) w
    change (P).left () j _ = l (regionLoops (C.regions j) (p j) (a j) w) at hl
    change q (l.symm ((P).left () j _)) = 1
    exact (congrArg (fun t ↦ q (l.symm t)) hl).trans <|
      (congrArg q (l.symm_apply_apply _)).trans (hoverlap j w)
  obtain ⟨E, hOld, hNew⟩ := (P).exists_mulEquiv_vertexQuotient q' (hq.comp l.symm.surjective) hover
  let labels : (α ⊕ (Unit × {j : κ // j ≠ pref})) ≃ (α ⊕ {j : κ // j ≠ pref}) :=
    Equiv.sumCongr (Equiv.refl _) (Equiv.uniqueProd _ Unit)
  let R := E.trans (FreeGroup.freeGroupCongr labels)
  let π := QuotientGroup.mk' ((P).vertexRelations q')
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective ((P).vertexRelations q')
  refine ⟨R.toMonoidHom.comp π, R.surjective.comp hπ, ?_, ?_, ?_⟩
  · exact (MonoidHom.ker_comp_of_injective π R.toMonoidHom R.injective).trans <|
      (QuotientGroup.ker_mk' ((P).vertexRelations q')).trans (vertexRelations_eq_native C x y p pref a b q)
  · intro z
    have hz : (P).fromU (l z) = leftLoops e x z := DFunLike.congr_fun (fromU_native C x y p pref a b) z
    change FreeGroup.map labels (E (π (leftLoops e x z))) = _
    have ho := (congrArg (fun g ↦ E (π g)) hz.symm).trans (hOld (l z))
    refine (congrArg (FreeGroup.map labels) ho).trans ?_
    change FreeGroup.map labels (FreeGroup.map Sum.inl (q (l.symm (l z)))) = _
    rw [l.symm_apply_apply]
    exact FreeGroup.map.comp Sum.inl labels (q z)
  · intro j hj
    change FreeGroup.map labels (E (π ((P).stableLetter () j))) = _
    exact congrArg (FreeGroup.map labels) (hNew () j hj)

end ExoticS4.OpenGlue
