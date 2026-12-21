import ACSP.CentralClassTwist

/-! # The effect of the scalar change of variables on a good Hecke operator -/
namespace ACSP.LocalGroups.Norms
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset
open Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {Γ : Subgroup L.H} {U V : OpenSubgroup L.H}
    {p r q : HeightOneSpectrum (𝓞 F)} {K : Type} [Field K]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
open CentralTwist
variable (cv : IsCompact (V : Set L.H)) (cu : IsCompact (U : Set L.H))
    (hv : N.Good V p r q) (hu : N.Good U p r q)
local notation "T" => operator cv (Subtype.mk q hv : N.primes V p r)
local notation "Q" => operator cu (Subtype.mk q hu : N.primes U p r)

/-- The same representatives work at both levels whenever both are full at q. -/
theorem common_reps (inc : U ≤ V) (f : Classes Γ V.toSubgroup → K) (x : L.H) :
    hecke K Γ V.toSubgroup (T).S f (DoubleCoset.mk Γ V.toSubgroup x) =
      ∑ d ∈ (Q).S, f (DoubleCoset.mk Γ V.toSubgroup (x*d)) := by
  have inside (d) (hd : d ∈ (Q).S) : d ∈ doubleCoset (T).element V.toSubgroup V.toSubgroup := by
    obtain ⟨u,hu',w,hw,e⟩ := mem_doubleCoset.mp ((Q).inside d hd)
    exact mem_doubleCoset.mpr ⟨_,inc hu',_,inc hw,e⟩
  have unique (a) (ha : a ∈ doubleCoset (T).element V.toSubgroup V.toSubgroup) :
      ∃! d, d ∈ (Q).S ∧ d⁻¹*a ∈ V.toSubgroup := by
    obtain ⟨b,hb,ba⟩ := ((T).unique a ha).exists
    have small : b ∈ doubleCoset (Q).element U.toSubgroup U.toSubgroup := by
      obtain ⟨u,rfl⟩ := (T).support hb
      exact mem_doubleCoset.mpr ⟨_,hu.full.incl _ (hv.full.proj _ u.property),
        1,U.one_mem,(mul_one _).symm⟩
    obtain ⟨d,hd,db⟩ := ((Q).unique b small).exists
    have da : d⁻¹*a ∈ V.toSubgroup := by
      simpa only [mul_assoc,mul_inv_cancel_left] using V.mul_mem (inc db) ba
    refine ⟨d,⟨hd,da⟩,fun e he => (Q).representatives.distinct _ he.1 _ hd ?_⟩
    have large : e⁻¹*d ∈ V := by
      simpa [mul_assoc] using V.mul_mem he.2 (V.inv_mem da)
    have supported {t} (ht : t ∈ (Q).S) : t ∈ (L.factor q).incl.range := by
      obtain ⟨u,e⟩ := (Q).local_support ht
      exact ⟨u,e.symm⟩
    have loc : e⁻¹*d ∈ (L.factor q).incl.range :=
      (L.factor q).incl.range.mul_mem ((L.factor q).incl.range.inv_mem
        (supported he.1)) (supported hd)
    obtain ⟨u,eq⟩ := loc
    rw [← eq] at large ⊢
    apply hu.full.incl
    have g : (L.factor q).proj ((L.factor q).incl u) ∈ L.K q := hv.full.proj _ large
    rwa [(L.factor q).left] at g
  rw [hecke_eq_of_representatives (T).inside (T).unique inside unique]
  exact hecke_apply (.of_double_coset _ inside unique) _ _

variable {c : L.H →* L.H} (ct : Continuous c) (z : ∀ x a, Commute (c x) a)
    (rat : ∀ x ∈ Γ, c x ∈ Γ)

include rat in
theorem twist_eigen (hu' : N.Good (level ct V) p r q) (n : ℕ) (y : L.H)
    {f : Classes Γ V.toSubgroup → K} {a b : K}
    (h : hecke K Γ V.toSubgroup (T).S f = a • f)
    (hc : translate K Γ V.toSubgroup (c (T).element) f = b • f) :
    hecke K Γ (level ct V).toSubgroup
      (operator (CentralTwist.compact ct cv) (⟨q,hu'⟩ : N.primes (level ct V) p r)).S
      (change ct z n y f) = (b^n * a) • change ct z n y f := by
  funext u
  let D := operator (CentralTwist.compact ct cv) (⟨q,hu'⟩ : N.primes (level ct V) p r)
  rw [← out_eq' u,hecke_apply D.representatives,Pi.smul_apply,smul_eq_mul,change_mk ct z rat,
    mul_assoc]
  have e := congrFun h (DoubleCoset.mk Γ V.toSubgroup (move z n y u.out))
  rw [common_reps cv (CentralTwist.compact ct cv) hv hu' inf_le_left,Pi.smul_apply,smul_eq_mul] at e
  rw [← e,Finset.mul_sum]
  exact Finset.sum_congr rfl fun d hd => change_term ct z rat n y u.out hc (D.inside d hd)

end
end ACSP.LocalGroups.Norms
