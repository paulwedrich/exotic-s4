import ExoticS4.Lib.HomotopySphere.VanKampen.UniversalProperty
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Adjoining stable letters to a free center quotient

If every overlap group dies in a given free quotient of the center, then
killing the images of the center kernel and the side groups freely adjoins
the cover's nonpreferred stable letters. This allows successive open
attachments without requiring all the side pieces to be disjoint at once.
-/

set_option autoImplicit false

open Set

namespace OAI.AlgebraicTopology.VanKampen.StarCover

variable {X ι κ α : Type*} [TopologicalSpace X] (P : StarCover ι κ X)
  (q : P.CenterGroup →* FreeGroup α)

/-- Relations imposed by killing the center kernel and all the side groups. -/
noncomputable def vertexRelations : Subgroup (Loops X P.basepoint) :=
  Subgroup.normalClosure (P.fromU '' (q.ker : Set P.CenterGroup) ∪ ⋃ i, range (P.fromV i))

instance : (P.vertexRelations q).Normal :=
  Subgroup.normalClosure_normal

/-- A surjective free quotient of the center that kills all overlaps extends
to the quotient of the ambient group by the vertex relations. It preserves
the center generators and takes each new stable letter to its own generator. -/
theorem exists_mulEquiv_vertexQuotient (hq : Function.Surjective q)
    (hoverlap : ∀ i j z, q (P.left i j z) = 1) :
    ∃ e : (Loops X P.basepoint ⧸ P.vertexRelations q) ≃*
        FreeGroup (α ⊕ (ι × {j : κ // j ≠ P.preferred})),
      (∀ z, e (QuotientGroup.mk' _ (P.fromU z)) = FreeGroup.map Sum.inl (q z)) ∧
        ∀ i j (hj : j ≠ P.preferred),
          e (QuotientGroup.mk' _ (P.stableLetter i j)) = FreeGroup.of (Sum.inr (i, ⟨j, hj⟩)) := by
  classical
  let β := ι × {j : κ // j ≠ P.preferred}
  let old : FreeGroup α →* FreeGroup (α ⊕ β) := FreeGroup.map Sum.inl
  let label (i : ι) (j : κ) : FreeGroup (α ⊕ β) :=
    if hj : j = P.preferred then 1 else FreeGroup.of (Sum.inr (i, ⟨j, hj⟩))
  have hc : P.Compatible (old.comp q) (fun _ ↦ 1) label := by
    refine ⟨fun i ↦ ?_, fun i j z ↦ ?_⟩
    · simp [label]
    · simp [hoverlap i j z]
  obtain ⟨F, ⟨hF₀, hFᵢ, hFlabel⟩, _⟩ := P.mapping hc
  let N := P.vertexRelations q
  have hN : N ≤ F.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ (⟨z, hz, rfl⟩ | hz)
    · change F (P.fromU z) = 1
      rw [show F (P.fromU z) = old (q z) from DFunLike.congr_fun hF₀ z, q.mem_ker.mp hz, map_one]
    · obtain ⟨i, z, rfl⟩ := mem_iUnion.mp hz
      exact DFunLike.congr_fun (hFᵢ i) z
  let π := QuotientGroup.mk' N
  let FQ := QuotientGroup.lift N F hN
  let inc := π.comp P.fromU
  have hinc : q.ker ≤ inc.ker := by
    intro z hz
    change π (P.fromU z) = 1
    apply (QuotientGroup.eq_one_iff _).mpr
    exact Subgroup.subset_normalClosure (Or.inl ⟨z, hz, rfl⟩)
  have hside (i : ι) (z : P.SideGroup i) : π (P.fromV i z) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr <| Subgroup.subset_normalClosure <|
      Or.inr (mem_iUnion.mpr ⟨i, mem_range_self z⟩)
  let centerBack := q.liftOfSurjective hq ⟨inc, hinc⟩
  have centerBack_apply (z : P.CenterGroup) : centerBack (q z) = π (P.fromU z) :=
    q.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hq) ⟨inc, hinc⟩ z
  let backLabel : α ⊕ β → Loops X P.basepoint ⧸ N :=
    Sum.elim (fun a ↦ centerBack (FreeGroup.of a)) (fun b ↦ π (P.stableLetter b.1 b.2.val))
  let R := FreeGroup.lift backLabel
  have hRold : R.comp old = centerBack := by
    apply FreeGroup.lift.symm.injective
    funext a
    change R (old (FreeGroup.of a)) = centerBack (FreeGroup.of a)
    simp [old, R, backLabel]
  have hRF : R.comp F = π := by
    apply P.unique_lift
    · apply MonoidHom.ext
      intro z
      change R (F (P.fromU z)) = π (P.fromU z)
      rw [show F (P.fromU z) = old (q z) from DFunLike.congr_fun hF₀ z,
        show R (old (q z)) = centerBack (q z) from DFunLike.congr_fun hRold (q z),
        centerBack_apply]
    · intro i
      apply MonoidHom.ext
      intro z
      change R (F (P.fromV i z)) = π (P.fromV i z)
      rw [show F (P.fromV i z) = 1 from DFunLike.congr_fun (hFᵢ i) z, map_one, hside]
    · intro i j
      change R (F (P.stableLetter i j)) = π (P.stableLetter i j)
      rw [hFlabel]
      by_cases hj : j = P.preferred
      · subst j
        simp [label]
      · simp [label, hj, R, backLabel]
  have hFR : FQ.comp R = MonoidHom.id _ := by
    apply FreeGroup.lift.symm.injective
    funext b
    change FQ (R (FreeGroup.of b)) = FreeGroup.of b
    rw [show R (FreeGroup.of b) = backLabel b from FreeGroup.lift_apply_of]
    rcases b with a | b
    · obtain ⟨z, hz⟩ := hq (FreeGroup.of a)
      change FQ (centerBack (FreeGroup.of a)) = FreeGroup.of (Sum.inl a)
      rw [← hz, centerBack_apply, show FQ (π (P.fromU z)) = F (P.fromU z) from rfl,
        show F (P.fromU z) = old (q z) from DFunLike.congr_fun hF₀ z, hz]
      exact FreeGroup.map.of
    · change F (P.stableLetter b.1 b.2.val) = FreeGroup.of (Sum.inr b)
      rw [hFlabel]
      simp [label, b.2.property]
  have hleft : Function.LeftInverse R FQ := by
    intro u
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective N u
    exact DFunLike.congr_fun hRF z
  have hright : Function.RightInverse R FQ := fun z ↦ DFunLike.congr_fun hFR z
  refine ⟨MulEquiv.ofBijective FQ ⟨hleft.injective, hright.surjective⟩, ?_, ?_⟩
  · intro z
    exact DFunLike.congr_fun hF₀ z
  · intro i j hj
    change F (P.stableLetter i j) = FreeGroup.of (Sum.inr (i, ⟨j, hj⟩))
    rw [hFlabel]
    simp [label, hj]

end OAI.AlgebraicTopology.VanKampen.StarCover
