import ACSP.ExactPrincipalCommutator
import ACSP.LastNoncentralUnit
import ACSP.TwoDimensionalUnits

/-! # Two-dimensional representations without a compactness assumption

The conjugates of a suitable element commute in the image. Hence
all squares preserve its eigenlines. So do principal units, since
their images have odd order. The exact commutator then fixes each
eigenvector, a contradiction. -/
namespace ACSP.OddDivision
open ClassSet Hermitian IsUltrametricDist
open scoped commutatorElement
noncomputable section
variable {D : Type} [NormedDivisionRing D] [IsUltrametricDist D]

open Module
variable [StarRing D] {K : Type} [Field K] [Algebra K D] (B : QuaternionModel K D)
    {k V : Type} [Field k] [IsAlgClosed k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V]

omit [IsUltrametricDist D] in
theorem moved_of_invertible_period {A : V ≃ₗ[k] V} (ne : A ≠ 1)
    {n : ℕ} (pos : (n:k) ≠ 0) (per : A^n = 1) :
    ∃ (c : k) (v : V), v ≠ 0 ∧ A v = c • v ∧ A v ≠ v := by
  let T := A.toLinearMap
  let W := LinearMap.range (T - LinearMap.id)
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr (by
    intro h
    apply ne
    apply LinearEquiv.ext
    intro x
    have mem : A x - x ∈ W := ⟨x,rfl⟩
    rw [h,Submodule.mem_bot,sub_eq_zero] at mem
    exact mem)
  have st : ∀ x ∈ W, T x ∈ W := by
    rintro _ ⟨y,rfl⟩
    exact ⟨T y,(map_sub T (T y) y).symm⟩
  let f : End k W := T.restrict st
  obtain ⟨c,hc⟩ := f.exists_eigenvalue
  obtain ⟨x,hx⟩ := hc.exists_hasEigenvector
  have nz : x.val ≠ 0 := fun h => hx.2 (Subtype.ext h)
  refine ⟨c,x.val,nz,congrArg Subtype.val hx.apply_eq_smul,?_⟩
  intro h
  obtain ⟨y,hy⟩ := x.property
  have p : Frequency.Periods T := by
    intro z
    refine ⟨n,pos,?_⟩
    rw [Module.End.pow_apply]
    change (⇑A)^[n] z = z
    rw [← LinearEquiv.pow_apply,per]
    rfl
  exact nz (Frequency.no_block p (c := 1) (y := y) (by rw [one_smul]; exact h)
    (by rw [one_smul]; exact hy))

theorem principal_trivial_away (π : Dˣ →* V ≃ₗ[k] V) (op : IsOpen (π.ker : Set Dˣ))
    (dim : finrank k V ≤ 2) {p : ℕ} (odd : Odd p) (hp : (p:k) ≠ 0) (small : ‖(p:D)‖ < 1)
    {d : Dˣ} (hd : d ∈ principalUnits D) (one : B.normUnits d = 1) : π d = 1 := by
  by_contra bad
  obtain ⟨a,na,ha,ne,conj⟩ := commuting_conjugates π B.normUnits op one hd bad
  obtain ⟨r,rev⟩ := reverse_norm_one B na
  obtain ⟨l,hl⟩ := ((principal_limit small ha).eventually
    (op.mem_nhds (show (1:Dˣ) ∈ π.ker from π.ker.one_mem))).exists
  have per : π a ^ (p^l) = 1 := by rw [← map_pow]; exact hl
  have hn : Odd (p^l) := odd.pow
  obtain ⟨c,v,nv,ev,moved⟩ := moved_of_invertible_period ne
    (by rw [Nat.cast_pow]; exact pow_ne_zero _ hp) per
  have ns : ¬ ∀ x, π a x = c • x := by
    intro sc
    have eq : π r * π a = π a * π r := by
      ext x
      rw [LinearEquiv.mul_apply,LinearEquiv.mul_apply,sc,sc,map_smul]
    have h := congrArg π rev
    rw [map_mul,map_mul,map_inv,eq,mul_left_inj] at h
    have sq1 : π a ^ 2 = 1 := by rw [sq]; exact (congrArg (· * π a) h).trans (inv_mul_cancel _)
    obtain ⟨m,hm⟩ := hn
    rw [hm] at per
    rw [pow_succ,pow_mul,sq1,one_pow,one_mul] at per
    exact ne per
  have squares (b : Dˣ) : ∃ t : k, t • v = π (b^2) v := by
    rw [map_pow]
    exact square_line dim nv ev ns _ (conj b) (by simpa only [map_inv,inv_inv] using conj b⁻¹)
  have principal (b : Dˣ) (hb : b ∈ principalUnits D) : ∃ t : k, t • v = π b v := by
    obtain ⟨_,⟨m,rfl⟩,pow⟩ := principal_period π op odd small hb
    have e : π ((b^(m+1))^2) = π b := by
      rw [← pow_mul,map_pow,show (m+1)*2 = 2*m+1+1 by omega,pow_succ,pow,one_mul]
    exact e ▸ squares (b^(m+1))
  obtain ⟨s,t,u,hs,hu,eq⟩ := exact_principal_commutator B na ha (two_unit odd small)
  apply moved
  rw [eq,map_commutatorElement]
  apply line_commutator _ (principal u hu)
  obtain ⟨x,hx⟩ := principal s hs
  obtain ⟨y,hy⟩ := squares t
  exact ⟨y*x,by rw [map_mul,LinearEquiv.mul_apply,← hy,map_smul,← hx,mul_smul]⟩

theorem principal_trivial_of_open [CharZero k] (π : Dˣ →* V ≃ₗ[k] V) (op : IsOpen (π.ker : Set Dˣ))
    (dim : finrank k V ≤ 2) {p : ℕ} (odd : Odd p) (small : ‖(p:D)‖ < 1)
    {d : Dˣ} (hd : d ∈ principalUnits D) (one : B.normUnits d = 1) : π d = 1 :=

  principal_trivial_away B π op dim odd (Nat.cast_ne_zero.mpr odd.pos.ne') small hd one

theorem principal_trivial_mod_two [CharP k 2] (π : Dˣ →* V ≃ₗ[k] V) (op : IsOpen (π.ker : Set Dˣ))
    (dim : finrank k V ≤ 2) {p : ℕ} (odd : Odd p) (small : ‖(p:D)‖ < 1)
    {d : Dˣ} (hd : d ∈ principalUnits D) (one : B.normUnits d = 1) : π d = 1 := by

  have hp : (p:k) ≠ 0 := by
    obtain ⟨m,hm⟩ := odd
    rw [hm,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
      show (2:k) = 0 by simpa using CharP.cast_eq_zero k 2,zero_mul,zero_add]
    exact one_ne_zero
  exact principal_trivial_away B π op dim odd hp small hd one

end
end ACSP.OddDivision
