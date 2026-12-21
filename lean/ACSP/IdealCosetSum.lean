import ACSP.ClassDifference

/-! # Pairing points in an ideal with the points in each of its cosets -/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Ideal Asymptotics
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Idl" => Ideal (𝓞 K)


variable (J : Ideal (𝓞 K))
local notation "Q" => (𝓞 K ⧸ J)
variable (t : 𝓞 K ⧸ J → 𝓞 K) (ht : ∀ a, Ideal.Quotient.mk J (t a) = a)

def cosetEquiv (ht : ∀ a, Ideal.Quotient.mk J (t a) = a) : (Q × J) ≃ 𝓞 K where
  toFun z := z.2.val + t z.1
  invFun x := (Ideal.Quotient.mk J x, ⟨x - t (Ideal.Quotient.mk J x),
    Ideal.Quotient.eq.mp (ht _).symm⟩)
  left_inv z := by
    rcases z with ⟨a,y⟩
    have e : Ideal.Quotient.mk J y.val = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr y.property
    simp [map_add,e,ht]
  right_inv x := sub_add_cancel _ _

def offset (J : Idl) (f : 𝓞 K → ℂ) (x : 𝓞 K) :=
  f x - (J.absNorm : ℂ) * (J : Set (𝓞 K)).indicator f x

def paired (J : Idl) (f : 𝓞 K → ℂ) (y : 𝓞 K) (x : J) := f (x.val+y) - f x.val

omit [NumberField K] in
theorem paired_sum {f : 𝓞 K → ℂ} (hf : Summable f) (y : 𝓞 K) :
    Summable (paired J f y) := by
  have inj : Function.Injective (fun x : J => x.val+y) := fun _ _ h => Subtype.ext (add_right_cancel h)
  exact (hf.comp_injective inj).sub (hf.comp_injective Subtype.val_injective)

include ht in
theorem coset_sum [Fintype (𝓞 K ⧸ J)] {f : 𝓞 K → ℂ} (hf : Summable f) :
    ∑' x, offset J f x = ∑ a : Q, ∑' x : J, paired J f (t a) x := by
  let e := cosetEquiv J t ht
  have su := e.summable_iff.mpr hf
  have eq : ∑' x, f x = ∑ a : Q, ∑' x : J, f (x.val+t a) := by
    rw [← e.tsum_eq f]
    change ∑' x, (f ∘ e) x = _
    rw [su.tsum_prod,tsum_fintype]
    rfl
  have sm : Summable (fun x : J => f x.val) := hf.comp_injective Subtype.val_injective
  have diff (a : Q) : (∑' x : J, paired J f (t a) x) =
      (∑' x : J, f (x.val+t a)) - ∑' x : J, f x.val :=
    (hf.comp_injective (i := fun x : J => x.val+t a)
      (fun _ _ h => Subtype.ext (add_right_cancel h))).tsum_sub sm
  unfold offset
  simp_rw [diff]
  rw [hf.tsum_sub ((hf.indicator (J : Set (𝓞 K))).mul_left _),tsum_mul_left,eq,
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Nat.card_eq_fintype_card,← tsum_subtype]
  rfl


open Arithmetic.FiniteIsometries

omit [NumberField K] in
theorem nonzero_mod (v : Pl) {m : ℕ} (pos : 0 < m) (gt : m < below v) :
    Ideal.Quotient.mk v.asIdeal (m : 𝓞 K) ≠ 0 := by
  rw [map_natCast,Ne,CharP.cast_eq_zero_iff (𝓞 K ⧸ v.asIdeal) (below v)]
  exact Nat.not_dvd_of_pos_of_lt pos gt

theorem cosetChoice (v : Pl) {m : ℕ} (pos : 0 < m) (gt : m < below v) :
    ∃ r : 𝓞 K ⧸ v.asIdeal → 𝓞 K, (∀ a, Ideal.Quotient.mk v.asIdeal (r a) = a) ∧
      ∀ a, (m : 𝓞 K) ∣ r a := by
  let P := v.asIdeal
  have : P.IsMaximal := v.isMaximal
  let := Ideal.Quotient.field P
  let q := Ideal.Quotient.mk P
  choose f hf using Ideal.Quotient.mk_surjective (I := P)
  refine ⟨fun a => (m : 𝓞 K) * f (a / q m),?_,fun a => dvd_mul_right _ _⟩
  intro a
  change q (_ * _) = a
  rw [map_mul,show q (f _) = _ from hf _,mul_div_cancel₀ _ (nonzero_mod v pos gt)]
end
end ACSP.PrimeSeries
