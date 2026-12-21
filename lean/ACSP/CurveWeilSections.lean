import ACSP.CurveTateCommutator

/-! # The alternating pairing from the sections of the elliptic curve -/
namespace ACSP.Arithmetic.HamiltonSplit.PrimeTate
open Inversion HamiltonCurve
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {w : Omega k}
    {p : ℕ} [hp : Fact p.Prime] (T : PrimeTate w p)
local notation "V" => Fin 2 → ℚ_[p]
local notation "O" => PadicInt.subring p

theorem fraction {y : V} (hy : IntegralRow O y) (a : ℚ_[p]) :
    ∃ n r : ℕ, T.point (a • y) = r • T.division y n := by
  obtain ⟨n,r,h⟩ := OddPlace.rational_parts (fun _ : Unit => a)
  refine ⟨n,r (),?_⟩
  rw [division,← map_nsmul,← Nat.cast_smul_eq_nsmul ℚ_[p],smul_smul,← div_eq_mul_inv,
    ← sub_eq_zero,← map_sub,← sub_smul,T.kernel]
  exact fun i => (O).mul_mem (h ()) (hy i)

variable [IsAlgClosed k] (D : CurveSections k p) (odd : Odd p)

include odd in
theorem division_surj (n : ℕ) (x : Points k) (hx : p^n • x = 0) :
    ∃ y : V, IntegralRow O y ∧ T.division y n = x := by
  let A := {z : Points k // p^n • z = 0}
  let row := fun a : Fin 2 → ZMod (p^n) => fun i => ((a i).val : ℚ_[p])
  have hr (a) : IntegralRow O (row a) := fun i => by
    change ((a i).val : ℚ_[p]) ∈ O
    rw [← PadicInt.coe_natCast]
    exact ((a i).val : ℤ_[p]).property
  let f : (Fin 2 → ZMod (p^n)) → A :=
    fun a => ⟨T.division (row a) n,T.division_killed (hr a) _⟩
  have inj : Function.Injective f := by
    intro a b eq
    have e : T.division (row a) n = T.division (row b) n := congrArg Subtype.val eq
    rw [division,division,← sub_eq_zero,← map_sub,T.kernel] at e
    funext i
    have hi := e i
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,row,← mul_sub,mul_comm _ ((_ : ℚ_[p]) - _),
      ← div_eq_mul_inv] at hi
    have div : (p : ℤ)^n ∣ ((a i).val : ℤ) - (b i).val := by
      rw [← DivisionBasis.int_fraction,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
      exact hi
    rwa [← Int.natCast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_natCast,
      Int.cast_natCast,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,sub_eq_zero] at div
  have card : Nat.card A = (p^n)^2 := torsion_card k (odd.pow (n := n))
  have : Finite A := (Nat.card_pos_iff.mp (card.symm ▸ pow_pos (pow_pos hp.out.pos _) 2)).2
  have onto := ((Nat.bijective_iff_injective_and_card f).mpr ⟨inj,by
    rw [Nat.card_fun,Nat.card_fin,Nat.card_zmod,card]⟩).2
  obtain ⟨a,ha⟩ := onto ⟨x,hx⟩
  exact ⟨_,hr a,congrArg Subtype.val ha⟩

def sectionWeil (odd : Odd p) : CurveWeil T where
  test y hy := (T.extend_test D odd y hy).choose
  add := by
    intro y z hy hz h x
    obtain ⟨n,hx⟩ := T.point_killed x
    rw [(T.extend_test D odd _ h).choose_spec x n hx,
      (T.extend_test D odd _ hy).choose_spec x n hx,(T.extend_test D odd _ hz).choose_spec x n hx,
      show T.division (y+z) n = T.division y n + T.division z n by
        rw [division,smul_add,map_add]; rfl]
    exact (D.level n).add_right hx (T.division_killed hy n) (T.division_killed hz n)
  alt := by
    intro y hy a
    obtain ⟨n,r,hr⟩ := T.fraction hy a
    have hd := T.division_killed hy n
    have hx : p^n • T.point (a • y) = 0 := by rw [hr,smul_comm,hd,smul_zero]
    rw [(T.extend_test D odd _ hy).choose_spec _ n hx,hr,(D.level n).multiple hd hd,
      (D.level n).alt hd,smul_zero]
  nontrivial := by
    obtain ⟨u,v,hu,hv,ne⟩ := D.first odd
    obtain ⟨x,hx,rfl⟩ := T.division_surj odd 1 u (by rwa [pow_one])
    obtain ⟨y,hy,rfl⟩ := T.division_surj odd 1 v (by rwa [pow_one])
    refine ⟨x,y,hx,hy,?_⟩
    have e := (T.extend_test D odd _ hy).choose_spec _ 1 (T.division_killed hx 1)
    rw [← pow_one (p : ℚ_[p])]
    exact ne_of_eq_of_ne e ne

theorem sectionWeil_test (x y : V) (hy : IntegralRow O y) (n : ℕ) (hx : p^n • T.point x = 0) :
    (T.sectionWeil D odd).test y hy (T.point x) = (D.level n).pair (T.point x) (T.division y n) :=
  (T.extend_test D odd _ hy).choose_spec x n hx

end
end ACSP.Arithmetic.HamiltonSplit.PrimeTate
