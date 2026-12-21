import ACSP.PicardTrace

/-!
# Passing from one component to a regular character

At consecutive principal levels the similitude quotient is a copy
of the additive residue field times one matrix space for each place.
Decomposing the extended vector gives a simultaneous character on
all factors. Its parameters on every linear factor are distinct.
-/
namespace ACSP.Picard
open Matrix Multiplicative Frequency Shear
open scoped Matrix

variable {t : ℕ} [Fact t.Prime] {I : Type} {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {ψ : ZMod t → kˣ}

theorem period {A : Type*} [AddCommGroup A] [Module (ZMod t) A] (a : Multiplicative A) :
    a^t = 1 := by
  apply toAdd.injective
  rw [toAdd_pow,← Nat.cast_smul_eq_nsmul (ZMod t),ZMod.natCast_self,zero_smul]
  rfl

theorem component [IsAlgClosed k] {A : Type} [AddCommGroup A] [Finite A]
    [Module (ZMod t) A] (tk : (t:k) ≠ 0) (ρ : Multiplicative A →* V ≃ₗ[k] V)
    (x : V) (nx : x ≠ 0) :
    ∃ χ : Multiplicative A →* kˣ, Occurs ρ χ x ∧
      ∃ y, y ≠ 0 ∧ Eigen ρ χ y := by
  have per : LocalPeriods ρ := fun g y => ⟨t,tk,by rw [period (t := t),map_one]; rfl⟩
  obtain ⟨χ,occ⟩ := detect ρ (fun a b => (Commute.all a b).map ρ) per x nx
  let _ := Fintype.ofFinite (Multiplicative A)
  have unit : (Fintype.card (Multiplicative A) : k) ≠ 0 := by
    rw [← Nat.card_eq_fintype_card]
    exact order_unit (fun a => ⟨t,tk,period a⟩)
  have fin : FiniteOrbit ρ χ x :=
    ⟨_,inferInstance,inferInstance,MonoidHom.id _,Function.surjective_id,unit,
      fun _ _ e => congrArg (fun g => twist ρ χ g x) e⟩
  obtain ⟨y,ny,hy,_⟩ := project ρ χ (MonoidHom.id _) occ fin
  exact ⟨χ,occ,y,ny,hy⟩

theorem same {G : Type*} [Group G] {ρ : G →* V ≃ₗ[k] V} {χ : G →* kˣ}
    {x : V} (occ : Occurs ρ χ x) {a : G} {s : kˣ} (eq : ρ a x = (s:k) • x) :
    χ a = s := by
  obtain ⟨f,nz,action⟩ := (functional _ _ _).mp occ
  have e := action a x
  rw [eq,map_smul,smul_eq_mul] at e
  exact Units.ext (mul_right_cancel₀ nz e.symm)

abbrev Quot (t : ℕ) (I : Type*) := Multiplicative (ZMod t × (I → Mat (ZMod t)))

variable [DecidableEq I]

def atPlace (i : I) (A : Mat (ZMod t)) : Quot t I := ofAdd (0,Pi.single i A)

theorem atPlace_add (i : I) (A B : Mat (ZMod t)) :
    atPlace i (A+B) = atPlace i A * atPlace i B := by
  apply toAdd.injective
  rw [toAdd_mul]
  simp [atPlace,Pi.single_add]

theorem params (add : ∀ a b, ψ (a+b) = ψ a * ψ b) (nt : ∃ y, ψ y ≠ 1)
    (χ : Quot t I →* kˣ)
    (eq : ∀ i A, trace A = 0 → χ (atPlace i A) = ψ (A 0 0 - A 1 1)) :
    ∃ c : I → ZMod t, ∀ i A, χ (atPlace i A) =
      ψ (trace (diagonal (roots (c i)) * A)) := by
  choose c h using fun i => extend add nt (χ := fun A => χ (atPlace i A))
    (fun A B => by rw [atPlace_add,map_mul]) (eq i)
  exact ⟨c,h⟩

/-- The character on the scalar multiplier is unrestricted. -/
theorem regular [IsAlgClosed k] [Finite I] [NeZero (2 : ZMod t)]
    (tk : (t:k) ≠ 0) (add : ∀ a b, ψ (a+b) = ψ a * ψ b) (nt : ∃ y, ψ y ≠ 1)
    (ρ : Quot t I →* V ≃ₗ[k] V) (x : V) (nx : x ≠ 0)
    (eq : ∀ i A, trace A = 0 → ρ (atPlace i A) x = (ψ (A 0 0 - A 1 1) : k) • x) :
    ∃ χ : Quot t I →* kˣ, ∃ y, y ≠ 0 ∧ Eigen ρ χ y ∧
      ∃ d : I → Fin 3 → ZMod t, (∀ i, Function.Injective (d i)) ∧
        ∀ i A, χ (atPlace i A) = ψ (trace (diagonal (d i) * A)) := by
  obtain ⟨χ,occ,y,ny,hy⟩ := component tk ρ x nx
  obtain ⟨c,hc⟩ := params add nt χ (fun i A z => same occ (eq i A z))
  exact ⟨χ,y,ny,hy,fun i => roots (c i),fun _ => distinct _,hc⟩

end ACSP.Picard
