import ACSP.SphericalProjection
import ACSP.TranslationMaps

/-!
# A character prescribed on the whole image of a linear map

Only the residue arithmetic, generation by shears, and strong
approximation at the chosen split place enter this step.
-/
namespace ACSP.Balls
open ClassSet Sp.Line Matrix
noncomputable section
variable {T k : Type} [Field k] [Group T] [TopologicalSpace T]

structure OddPlace (T k : Type) [Group T] [TopologicalSpace T] [Field k] (Δ : Subgroup T) where
  P : Type
  [field : Field P]
  O : Subring P
  π : Pˣ
  int : π.val ∈ O
  val : ∀ x : P, x ∈ O ∨ x⁻¹ ∈ O
  large : ∀ r : P, ∃ m : ℕ, (π.val^2)^m*r ∈ O
  F : Type
  [res : Field F]
  [finite : Fintype F]
  red : O →+* F
  onto : Function.Surjective red
  ker : ∀ x : O, red x = 0 → π.inv*x.val ∈ O
  ψ : F → kˣ
  add : ∀ x y, ψ (x+y) = ψ x * ψ y
  nt : ∃ x, ψ x ≠ 1
  card : (Fintype.card F : k) ≠ 0
  i : SL P →* T
  strong : Dense {t : T | ∃ δ ∈ Δ, ∃ g, t = δ * i g}

attribute [instance] OddPlace.field OddPlace.res OddPlace.finite

namespace OddPlace
variable {Δ : Subgroup T} (v : OddPlace T k Δ) {W : Submodule k (T → k)}

def Spherical (A : W →ₗ[k] T → k) :=
  ∀ g ∈ integralMatrices v.O, post W (v.i g) A = A

def Level (m : ℕ) (X : Matrix (Fin 2) (Fin 2) v.O) (g : SL v.P) :=
  g.val = 1 + v.π.val^(2*m+1) • X.map v.O.subtype

def Upper (m : ℕ) (a : v.F) (A : W →ₗ[k] T → k) :=
  ∀ X g, v.Level m X g → post W (v.i g) A = (v.ψ (a*v.red (X 0 1)) : k) • A

theorem prescribe (m : ℕ) {A : W →ₗ[k] T → k}
    (aut : ∀ y, A y ∈ functions k Δ)
    (var : ∃ y, Varies (A y)) (fixed : v.Spherical A) :
    ∃ a : v.F, a ≠ 0 ∧ ∃ B ∈ orbit ((post W).comp v.i) A, B ≠ 0 ∧ v.Upper m a B := by
  obtain ⟨y,hy⟩ := var
  obtain ⟨x,hx,ne⟩ := spherical_moved v.π v.val v.int v.large v.strong (aut y) hy
    (fun g hg => DFunLike.congr_fun (fixed g hg) y)
  exact odd_projection v.π v.int v.red v.onto v.ker v.ψ v.add v.nt v.card
    ((post W).comp v.i) fixed ⟨x,hx,fun h => ne (DFunLike.congr_fun h y)⟩ m

theorem upper_nonconstant (m : ℕ) {A : W →ₗ[k] T → k} (ne : A ≠ 0)
    {a : v.F} (nz : a ≠ 0) (h : v.Upper m a A) : ∃ y, Varies (A y) := by
  obtain ⟨x,hx⟩ := v.nt
  obtain ⟨u,hu⟩ := v.onto (x/a)
  let X := Matrix.single (0 : Fin 2) (1 : Fin 2) u
  let g := n (v.π.val^(2*m+1)*u.val)
  have lev : v.Level m X g := by
    unfold Level
    ext i j
    fin_cases i <;> fin_cases j <;> simp [g,n,X]
  have e := h X g lev
  rw [show X 0 1 = u by simp [X],hu,mul_div_cancel₀ _ nz] at e
  by_contra! bad
  have fixed : post W (v.i g) A = A := by
    ext y t
    exact by_contra fun hd => bad y ⟨t*v.i g,t,hd⟩
  have eq := smul_left_injective k ne (e.symm.trans (fixed.trans (one_smul k A).symm))
  exact hx (Units.ext eq)

end OddPlace
end
end ACSP.Balls
