import ACSP.SchrodingerScalar
import ACSP.WeilSimilitude

/-!
# Schrödinger operators on the full polarized space

Multiplication by the characters of the first coordinate and
translations of the second suffice to compute their commutant.
The half in the phase agrees with the normalization in the paper.
-/
namespace ACSP.Sp.Parameter
open Matrix Weil
noncomputable section

variable {k P I : Type} [Field k] [Field P] [TopologicalSpace P] [IsTopologicalRing P]
    [Fintype I] [DecidableEq I] {ψ ψ' : Multiplicative P →* kˣ}

abbrev Test (k I P : Type) [Field k] [TopologicalSpace P] := Schwartz k (I → P)

def S (lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a)))
    (v : Vec I P) (t : P) : Test k I P ≃ₗ[k] Test k I P :=
  Schwartz.operator (Homeomorph.subRight (v ∘ Sum.inr))
    (fun x => ψ (.ofAdd (t + (v ∘ Sum.inl) ⬝ᵥ (x - (2:P)⁻¹ • (v ∘ Sum.inr)))))
    (lc.comp_continuous (continuous_const.add
      (continuous_const.dotProduct (continuous_id.sub continuous_const))))

variable (lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a)))

omit [DecidableEq I] in
theorem apply_pair (u y : I → P) (t : P) (f : Test k I P) (x : I → P) :
    (S lc (Sum.elim u y) t f).val x =
      (ψ (.ofAdd (t + u ⬝ᵥ (x - (2:P)⁻¹ • y))) : k) * f.val (x-y) := rfl

omit [DecidableEq I] in
theorem scale_operator (lc' : IsLocallyConstant (fun a : P => ψ' (.ofAdd a)))
    (c : Pˣ) (rel : ∀ a, ψ' (.ofAdd a) = ψ (.ofAdd (c.val*a))) (v : Vec I P) (t : P) :
    S lc' v t = S lc (scale c v) (c.val*t) := by
  obtain ⟨u,y,rfl⟩ := Sp.split v
  apply LinearEquiv.ext
  intro f
  apply Subtype.ext
  funext x
  rw [pair,apply_pair,apply_pair,rel,mul_add,smul_dotProduct,smul_eq_mul]

theorem multipliers (nt : ∃ t, ψ (.ofAdd t) ≠ 1)
    (T : Test k I P →ₗ[k] Test k I P)
    (comm : ∀ v t f, T (S lc v t f) = S lc v t (T f)) : Schwartz.Multipliers T := by
  intro x y ne
  obtain ⟨i,h⟩ := Function.ne_iff.mp ne
  obtain ⟨t,ht⟩ := nt
  let u : I → P := Pi.single i (t / (x i - y i))
  have dif : u ⬝ᵥ x - u ⬝ᵥ y = t := by
    rw [← dotProduct_sub,single_dotProduct,Pi.sub_apply,div_mul_cancel₀ _ (sub_ne_zero.mpr h)]
  refine ⟨fun z => (ψ (.ofAdd (u ⬝ᵥ z)) : k),(S lc (Sum.elim u 0) 0).toLinearMap,
    (lc.comp Units.val).comp_continuous (continuous_const.dotProduct continuous_id),?_,?_,
    comm _ _⟩
  · intro eq
    have e : ψ (.ofAdd (u ⬝ᵥ x)) = ψ (.ofAdd (u ⬝ᵥ y)) := Units.ext eq
    apply ht
    rw [← dif,sub_eq_add_neg,ofAdd_add,ofAdd_neg,map_mul,map_inv,e,mul_inv_cancel]
  · intro f
    funext z
    simp only [LinearEquiv.coe_coe,apply_pair,smul_zero,sub_zero,zero_add,Pi.mul_apply]

theorem scalar (nt : ∃ t, ψ (.ofAdd t) ≠ 1)
    (T : Test k I P →ₗ[k] Test k I P)
    (comm : ∀ v t f, T (S lc v t f) = S lc v t (T f)) (φ : Test k I P)
    (one : φ.val 0 = 1) : ∃ a : k, ∀ f, T f = a • f := by
  apply Schwartz.scalar T (multipliers lc nt T comm) _ φ one
  intro x
  refine ⟨(S lc (Sum.elim 0 (-x)) 0).toLinearMap,fun f => ?_,comm _ _⟩
  simp [apply_pair]

/-- Mathlib's J has the opposite sign to the pairing with the
character coordinate first, so the central term is form w v / 2. -/
theorem product [CharZero P] (v w : Vec I P) (t r : P) :
    S lc v t * S lc w r = S lc (v+w) (t+r+form w v/2) := by
  obtain ⟨u,y,rfl⟩ := Sp.split v
  obtain ⟨a,b,rfl⟩ := Sp.split w
  have add : Sum.elim u y + Sum.elim a b = Sum.elim (u+a) (y+b) := by
    funext i
    cases i <;> rfl
  apply LinearEquiv.ext
  intro f
  apply Subtype.ext
  funext x
  have eq : t + u ⬝ᵥ (x - (2:P)⁻¹ • y) + (r + a ⬝ᵥ (x-y - (2:P)⁻¹ • b)) =
      t+r+(-(a ⬝ᵥ y)+b ⬝ᵥ u)/2 + (u+a) ⬝ᵥ (x-(2:P)⁻¹ • (y+b)) := by
    simp only [add_dotProduct,dotProduct_sub,dotProduct_smul,smul_eq_mul,
      dotProduct_add,dotProduct_comm b u]
    ring
  rw [LinearEquiv.mul_apply,apply_pair,apply_pair,add,apply_pair,form_pair,
    ← mul_assoc,← Units.val_mul,← map_mul,← ofAdd_add,eq,sub_sub]

end
end ACSP.Sp.Parameter
