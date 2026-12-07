import ExoticS4.Paper.Manifold.FourBarFreeBasis
import ExoticS4.Paper.Manifold.PolygonWords

/-!
# Polygon words in the actual four-bar group

The based covers use a loop through the side piece from the nonpreferred
overlap to the preferred one. The paper's stable letters go from the lower
seam to the higher one, so the two conventions have opposite orientation.
The polygon passage words then give marked elements of the actual free
fundamental group (X l.844–855).
-/

set_option autoImplicit false

noncomputable section

open OAI.AlgebraicTopology.VanKampen

namespace ExoticS4.KnotBar.FourBarAttachment

/-- Identify the order of the four attachments with the bar labels of the paper. -/
def stableLetterBar : Fin 4 ≃ Pi1.Bar where
  toFun := ![Pi1.Bar.b12, Pi1.Bar.b45, Pi1.Bar.b67, Pi1.Bar.b03]
  invFun
    | .b03 => 3
    | .b12 => 0
    | .b45 => 1
    | .b67 => 2
  left_inv i := by fin_cases i <;> rfl
  right_inv b := by cases b <;> rfl

private def invertFreeGenerators (A : Type) : FreeGroup A ≃* FreeGroup A :=
  let v : FreeGroup A →* FreeGroup A := FreeGroup.lift fun b ↦ (FreeGroup.of b)⁻¹
  have hh : v.comp v = MonoidHom.id _ := by
    apply FreeGroup.lift.symm.injective
    funext b
    change v (v (FreeGroup.of b)) = FreeGroup.of b
    simp [v]
  MonoidHom.toMulEquiv v v hh hh

variable (H₁₂ H₀₃ : KnotBarPiece) (a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ : Fin 2 → ℤ)
  (p : CableBar.Section × CableBar.Band)

local notation "Y" => Space H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
local notation "j" => coreMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃

/-- The inverse of the cover's chosen stable letter, with the corresponding
lower-to-higher label of the paper. -/
def paperStableLetter (b : Pi1.Bar) : Loops Y (j oBase) :=
  (basedStableLetters H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p (stableLetterBar.symm b))⁻¹

local notation "readBar" => paperStableLetter H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p

/-- The free group equivalence with the paper's labels and directions. -/
theorem exists_mulEquiv_paperStableLetters
    (h₁₂ : a₁₂ 1 + b₁₂ 1 = 0) (h₄₅ : a₄₅ 1 + b₄₅ 1 = 1) (h₀₃ : a₀₃ 1 + b₀₃ 1 = 0) :
    ∃ E : Loops Y (j oBase) ≃* FreeGroup Pi1.Bar, ∀ b, E (readBar b) = FreeGroup.of b := by
  obtain ⟨E, hE⟩ :=
    exists_mulEquiv_freeGroup H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p h₁₂ h₄₅ h₀₃
  let R := (E.trans (FreeGroup.freeGroupCongr stableLetterBar)).trans (invertFreeGenerators Pi1.Bar)
  refine ⟨R, fun b ↦ ?_⟩
  change invertFreeGenerators Pi1.Bar
    (FreeGroup.map stableLetterBar
      (E ((basedStableLetters H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p (stableLetterBar.symm b))⁻¹))) = _
  rw [map_inv, hE, map_inv, FreeGroup.map.of, Equiv.apply_symm_apply, map_inv]
  change ((FreeGroup.lift (fun b : Pi1.Bar ↦ (FreeGroup.of b)⁻¹)) (FreeGroup.of b))⁻¹ = _
  simp

/-- The element prescribed by a directed polygon passage in the actual
four-bar group. -/
def polygonPassageValue (passage : PolygonPassage) : Loops Y (j oBase) :=
  FreeGroup.lift readBar passage.word

/-- The product of the prescribed passages of the polygon circuit.
Geometric comparison with the normal circle is a separate step. -/
def polygonWordValue (i : Fin 4) : Loops Y (j oBase) :=
  ((polygonPassages i).map (polygonPassageValue H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p)).prod

/-- On the actual basis the four circuits have exactly the Nielsen words of
Theorem 2.2. -/
theorem polygonWordValue_eq_meridianWord (i : Fin 4) :
    polygonWordValue H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p i =
      FreeGroup.lift readBar (Pi1.meridianWord i) := by
  rw [← polygonCircuit_word, map_list_prod, List.map_map]
  rfl

/-- The prescribed circuit words are a free basis of the four-bar group.
The same conclusion holds for geometric polygon loops once their passage
classes are identified with these words. -/
theorem polygonWordValue_freeBasis
    (h₁₂ : a₁₂ 1 + b₁₂ 1 = 0) (h₄₅ : a₄₅ 1 + b₄₅ 1 = 1) (h₀₃ : a₀₃ 1 + b₀₃ 1 = 0) :
    ∃ B : FreeGroupBasis (Fin 4) (Loops Y (j oBase)),
      ∀ i, B i = polygonWordValue H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p i := by
  obtain ⟨E, hE⟩ :=
    exists_mulEquiv_paperStableLetters H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p h₁₂ h₄₅ h₀₃
  have h : E.toMonoidHom.comp (FreeGroup.lift readBar) = MonoidHom.id _ := by
    apply FreeGroup.lift.symm.injective
    funext b
    change E ((FreeGroup.lift readBar) (FreeGroup.of b)) = FreeGroup.of b
    rw [FreeGroup.lift_apply_of, hE]
  exact polygon_freeBasis_of_passages E
    (polygonPassageValue H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p) (fun passage ↦ DFunLike.congr_fun h passage.word)

/-- Killing the four prescribed polygon words kills the actual four-bar group. -/
theorem normalClosure_polygonWordValue
    (h₁₂ : a₁₂ 1 + b₁₂ 1 = 0) (h₄₅ : a₄₅ 1 + b₄₅ 1 = 1) (h₀₃ : a₀₃ 1 + b₀₃ 1 = 0) :
    Subgroup.normalClosure
      (Set.range (polygonWordValue H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p)) = ⊤ := by
  obtain ⟨E, hE⟩ :=
    exists_mulEquiv_paperStableLetters H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p h₁₂ h₄₅ h₀₃
  let ρ : FreeGroup Pi1.Bar →* Loops Y (j oBase) := FreeGroup.lift readBar
  have hρ : ρ = E.symm.toMonoidHom := by
    apply FreeGroup.lift.symm.injective
    funext b
    change ρ (FreeGroup.of b) = E.symm (FreeGroup.of b)
    rw [show ρ (FreeGroup.of b) = readBar b from FreeGroup.lift_apply_of, MulEquiv.eq_symm_apply]
    exact hE b
  have hs : Function.Surjective ρ := by
    rw [hρ]
    exact E.symm.surjective
  have h := congrArg (Subgroup.map ρ) Pi1.normalClosure_meridianWord
  rw [Subgroup.map_normalClosure _ ρ hs, ← Set.range_comp, Subgroup.map_top_of_surjective ρ hs] at h
  convert h using 3
  funext i
  exact polygonWordValue_eq_meridianWord H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p i

end ExoticS4.KnotBar.FourBarAttachment
