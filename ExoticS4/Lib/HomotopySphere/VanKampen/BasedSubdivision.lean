import ExoticS4.Lib.HomotopySphere.VanKampen.Paths
import Mathlib.Data.List.OfFn
import Mathlib.Topology.Subpath

/-!
# Based subpaths and their product

Bring the successive segments of one path to a common basepoint using
arbitrary tails. In traversal order the intermediate tails cancel, leaving
the entire intervening subpath with just its two outer tails.
-/

set_option autoImplicit false

noncomputable section

open scoped unitInterval OAI.AlgebraicTopology.VanKampen

namespace OAI.AlgebraicTopology.VanKampen

local notation "cl" => Path.Homotopic.Quotient.mk

variable {X : Type*} [TopologicalSpace X] {x y w : X} {n : ℕ}

/-- The class of one subpath, based by the two tails at its endpoints. -/
def basedSubpath (γ : Path x y) (t : Fin (n + 1) → I) (tail : ∀ i, Path w (γ (t i)))
    (i : Fin n) : Loops X w :=
  toLoop (cl (tail i.castSucc) ▷ cl (γ.subpath (t i.castSucc) (t i.succ)) ▷ (cl (tail i.succ)).symm)

/-- In traversal order, the product of the based segments is the full subpath
with its two outer tails. There is no restriction on the intermediate tails. -/
theorem prod_basedSubpath (γ : Path x y) (t : Fin (n + 1) → I) (tail : ∀ i, Path w (γ (t i))) :
    (List.ofFn (basedSubpath γ t tail)).prod =
      toLoop (cl (tail 0) ▷ cl (γ.subpath (t 0) (t (Fin.last n))) ▷ (cl (tail (Fin.last n))).symm) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
    let t' : Fin (n + 1) → I := fun i ↦ t i.castSucc
    let tail' : ∀ i, Path w (γ (t' i)) := fun i ↦ tail i.castSucc
    change (List.ofFn (basedSubpath γ t' tail')).prod * basedSubpath γ t tail (Fin.last n) = _
    rw [ih t' tail']
    apply toPathClass_injective w
    simp only [basedSubpath, toPathClass_mul, toPathClass_toLoop, Path.Homotopic.Quotient.trans_assoc,
      t', tail', Fin.castSucc_zero, Fin.succ_last, left_cancelled]
    congr 1
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.mk_subpath_trans_mk_subpath]

/-- For a closed path subdivided from zero to one, choosing the same outer
tail at both ends makes the product equal to the full based loop. -/
theorem prod_basedSubpath_loop (γ : Path x x) (t : Fin (n + 1) → I)
    (tail : ∀ i, Path w (γ (t i))) (a : Path w x)
    (h₀ : t 0 = 0) (h₁ : t (Fin.last n) = 1)
    (ha₀ : tail 0 = a.cast rfl ((congrArg (fun s : I ↦ γ s) h₀).trans γ.source))
    (ha₁ : tail (Fin.last n) = a.cast rfl ((congrArg (fun s : I ↦ γ s) h₁).trans γ.target)) :
    (List.ofFn (basedSubpath γ t tail)).prod = toLoop (cl a ▷ cl γ ▷ (cl a).symm) := by
  have he : γ.subpath (t 0) (t (Fin.last n)) =
      γ.cast ((congrArg (fun s : I ↦ γ s) h₀).trans γ.source)
        ((congrArg (fun s : I ↦ γ s) h₁).trans γ.target) := by
    apply Path.ext
    funext s
    simp [Path.subpath, h₀, h₁]
  rw [prod_basedSubpath, ha₀, ha₁, he]
  simp only [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans]
  apply congrArg toLoop
  apply congrArg Path.Homotopic.Quotient.mk
  apply Path.ext
  funext s
  simp only [Path.trans_apply, Path.symm_apply, Path.cast_coe]

end OAI.AlgebraicTopology.VanKampen
