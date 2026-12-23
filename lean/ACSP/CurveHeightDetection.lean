import ACSP.CurveHeightKernel
import ACSP.CurveDivisionBasis

/-! # Detecting endomorphisms of height less than p² on two p-torsion points -/
namespace ACSP.Inversion.HamiltonCurve.Abscissa
open WeierstrassCurve Polynomial Filter
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2]

variable [IsAlgClosed k]

theorem torsion_basis {p : ℕ} [hp : Fact p.Prime] (V : Type) [AddCommGroup V]
    [Module (ZMod p) V] (count : Nat.card V = p^2) :
    Nonempty (Module.Basis (Fin 2) (ZMod p) V) := by
  have : Finite V := (Nat.card_pos_iff.mp (count.symm ▸ pow_pos hp.out.pos 2)).2
  let _ := Fintype.ofFinite V
  have : Module.Finite (ZMod p) V := .of_finite
  have dim : Module.finrank (ZMod p) V = 2 := by
    rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := ZMod p),ZMod.card] at count
    exact Nat.pow_right_injective hp.out.two_le count
  exact ⟨Module.finBasisOfFinrankEq (ZMod p) V dim⟩

theorem action_bound {p : ℕ} [Fact p.Prime] (V : Type) [AddCommGroup V]
    [Module (ZMod p) V] [Finite V] (count : Nat.card V = p^2)
    {J : Type} [Finite J] (act : J → V →+ V)
    (faith : ∀ i j, (∀ x, act i x = act j x) → i = j) : Nat.card J ≤ p^4 := by
  obtain ⟨b⟩ := torsion_basis (p := p) V count
  let ev : J → Fin 2 → V := fun i j => act i (b j)
  have faithful : Function.Injective ev := by
    intro i j same
    have e : (act i).toZModLinearMap p = (act j).toZModLinearMap p :=
      b.ext (fun l => congrFun same l)
    exact faith i j (fun x => DFunLike.congr_fun e x)
  have cap := Nat.card_le_card_of_injective ev faithful
  rw [Nat.card_fun,Nat.card_fin,count,← pow_mul] at cap
  exact cap

theorem detection {p : ℕ} (hp : p.Prime) (odd : Odd p)
    {J : Type} [Finite J] (w : J → AddMonoid.End (Points k))
    (inj : Function.Injective w) (n : ℕ) (small : n < p^2)
    (h : ∀ i j, BoundedX (w i - w j) n) : Nat.card J ≤ p^4 := by
  have : Fact p.Prime := ⟨hp⟩
  let V := (p • AddMonoidHom.id (Points k)).ker
  have count : Nat.card V = p^2 := torsion_card k odd
  have : Finite V := (Nat.card_pos_iff.mp (count.symm ▸ pow_pos hp.pos 2)).2
  let _ := Fintype.ofFinite V
  let _ : Module (ZMod p) V := AddCommGroup.zmodModule (show ∀ x : V, p • x = 0 from
    fun x => Subtype.ext x.property)
  let act (i : J) : V →+ V := ((w i).comp V.subtype).codRestrict V (by
    intro x
    change p • (w i) x.val = 0
    rw [← map_nsmul,show p • x.val = 0 from x.property,map_zero])
  apply action_bound (p := p) V count act
  intro i j same
  apply inj
  by_contra diff
  apply small.not_ge
  rw [← count]
  apply (h i j).kernel (sub_ne_zero.mpr diff) V Subtype.val Subtype.val_injective
  intro x
  have e : (w i) x.val = (w j) x.val := congrArg (fun z : V => z.val) (same x)
  exact sub_eq_zero.mpr e

theorem box_size (C : ℕ) :
    ∃ p L : ℕ, p.Prime ∧ Odd p ∧ C*L^2 < p^2 ∧ p^4 < L^5 := by
  let t := C+2
  have ht : 0 < t := by unfold t; omega
  obtain ⟨p,ge,hp⟩ := Nat.exists_infinite_primes (t^5+3)
  let L := p / t + 1
  have upper : p < t * L := Nat.lt_mul_div_succ p ht
  have big : t^4 < L := by
    by_contra! h
    have q := Nat.mul_le_mul_left t h
    rw [← pow_succ'] at q
    change t * L ≤ t^5 at q
    omega
  have lower : t * L ≤ 2*p := by
    have h := Nat.div_mul_le_self p t
    have t_le : t ≤ t^5 := Nat.le_self_pow (by decide) _
    unfold L
    rw [mul_add,mul_one,mul_comm t (p/t)]
    omega
  refine ⟨p,L,hp,hp.odd_of_ne_two (by omega),?_,?_⟩
  · have e : 4*C < t^2 := by unfold t; nlinarith
    have r := Nat.mul_lt_mul_of_pos_right e (show 0 < L^2 by unfold L; positivity)
    rw [← mul_pow] at r
    have q := Nat.pow_le_pow_left lower 2
    rw [mul_pow] at q
    nlinarith
  · apply lt_of_le_of_lt (Nat.pow_le_pow_left upper.le 4)
    rw [mul_pow,pow_succ' L 4]
    exact Nat.mul_lt_mul_of_pos_right big (by unfold L; positivity)

end
end ACSP.Inversion.HamiltonCurve.Abscissa
