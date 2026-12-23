import ACSP.HurwitzCentralDescent

/-! # The inflation lemma in cochain form

G is the finite symplectic group and Q its projective quotient.
The same argument allows a cubic factor. X is the lattice group,
with a homomorphism from the group lifting the outer plane.
-/
namespace ACSP.Hurwitz.Inflation
open ProductCohomology Module
noncomputable section

variable {G L P F k : Type} [Group G] [Group L] [Group P] [Field F] [Field k]

variable {A B C R D Q X : Type} [Group A] [Group B] [Group C] [Group R] [Group D]
    [Group Q] [Group X] {ρ : G →* Functions F k ≃ₗ[k] Functions F k}
    (T : Planes ρ A B C R D P)
    (τ : Q →* (S F k) ≃ₗ[k] (S F k))
    (π : G →* Q) (onto : Function.Surjective π)
    (act : ∀ g v, (τ (π g) v).val = ρ g v.val)

include T act in
theorem quotient_free : NoFixed τ := by
  intro v h
  apply Subtype.ext
  exact free ρ T v.val (fun g => (act g v).symm.trans (congrArg Subtype.val (h _)))

include T act onto in
theorem inflation_two [Finite G] [Fintype F] [CharP k 2] (two : (2 : F) ≠ 0)
    (central : ∀ x, π x = 1 → ∀ g, x*g = g*x)
    (p : X →* Q) (j : P →* X) (outer : ∀ u, p (j u) = π (T.ι (T.outer.q u))) :
    InjectiveTwo τ p := by
  rintro β coc ⟨a,ha⟩
  let b (g h : G) := (β (π g) (π h)).val
  have bc : Two ρ b := by
    intro x y z
    have e := congrArg Subtype.val (coc (π x) (π y) (π z))
    simp only [Submodule.coe_add,act] at e
    simp only [b,map_mul]
    exact e
  have bp (g h : P) : b (T.ι (T.outer.q g)) (T.ι (T.outer.q h)) =
      boundary ((ρ.comp T.ι).comp T.outer.q) (fun u => (a (j u)).val) g h := by
    unfold b
    rw [← outer,← outer,ha,boundary,boundary,map_mul]
    simp only [MonoidHom.comp_apply,outer,Submodule.coe_add,Submodule.coe_sub,act]
  obtain ⟨c,mc,hc⟩ := second_class ρ T two b bc (fun _ _ => (β _ _).property)
    (fun u => (a (j u)).val) (fun _ => (a _).property) bp
  refine central_descent τ π onto central (quotient_free T τ π act) β
    (fun g => ⟨c g,mc g⟩) ?_
  intro g h
  apply Subtype.ext
  simp only [boundary,MonoidHom.comp_apply,Submodule.coe_sub,Submodule.coe_add,act]
  exact hc g h

def Generates {V : Type} [AddCommGroup V] [Module k V]
    (σ : Q →* V ≃ₗ[k] V) (e : Q → V) : Prop :=
  One σ e ∧ (∀ f, One σ f → ∃ a : k, ∃ w, ∀ g, f g = a • e g + diff σ g w) ∧
    ∀ a : k, ∀ w, (∀ g, a • e g = diff σ g w) → a = 0

include T act onto in
theorem inflation_one [Finite G] [Fintype F] [CharP k 2]
    (e : Q → S F k) (ev : ∀ g, (e (π g)).val = diff ρ g (delta F k)) : Generates τ e := by
  refine ⟨?_,?_,?_⟩
  · intro g l
    obtain ⟨x,rfl⟩ := onto g
    obtain ⟨y,rfl⟩ := onto l
    apply Subtype.ext
    rw [← map_mul,Submodule.coe_add,act,ev,ev,ev]
    simp only [diff,map_mul,LinearEquiv.mul_apply,map_sub]
    abel
  · intro f hf
    let u (g : G) := (f (π g)).val
    have co : One ρ u := by
      intro x y
      unfold u
      rw [map_mul,hf _ _,Submodule.coe_add,act]
    obtain ⟨v,even,hv⟩ := first_class ρ T u co (fun g => (f (π g)).property)
    let w := v - v 0 • delta F k
    have mw : w ∈ S F k := by
      refine ⟨?_,(norm_zero _).mp ?_⟩
      · simp [w,delta_zero]
      unfold w
      rw [map_sub,map_smul,even,delta_even,smul_zero,sub_self]
    refine ⟨v 0,⟨w,mw⟩,?_⟩
    intro g
    obtain ⟨x,rfl⟩ := onto g
    apply Subtype.ext
    simp only [diff,Submodule.coe_add,Submodule.coe_smul_of_tower,Submodule.coe_sub,act,ev]
    change u x = _
    rw [hv]
    simp only [diff,w,map_sub,map_smul,smul_sub]
    abel
  intro a w hw
  apply evaluation_unique ρ (free ρ T) a w.val w.property
  intro g
  have eq := congrArg Subtype.val (hw (π g))
  simpa only [diff,Submodule.coe_smul_of_tower,Submodule.coe_sub,ev,act] using eq

end
end ACSP.Hurwitz.Inflation
