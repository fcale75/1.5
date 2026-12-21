import ACSP.SatakeTraceSpan
import ACSP.CompactTraceLifting

/-! # Simultaneous approximation by one degree-one Frobenius -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset
open Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {Γ : Subgroup L.H} {U V : OpenSubgroup L.H}
    {p : HeightOneSpectrum (𝓞 F)}
    {D : Type} [NormedDivisionRing D] {r : L.Place Dˣ}
    {A : Type} [DivisionRing A] [StarRing A] [Algebra F A] {B : QuaternionModel F A}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
open QuadraticForms Weil HeightOneSpectrum
local notation "K₂" => PadicAlgCl 2
local notation "R" => quadraticReciprocity F
open OddDivision Picard
attribute [local instance] PrimeTopology.field PrimeTopology.charZero


open Arithmetic
variable {Z : LocalNorms (F := F) L} (J : LocalAlgebras B Z)


open ClassSet.Neighbor

open LocalInertia


open Arithmetic.FiniteIsometries Arithmetic.FiniteIsometries.AtOdd

variable {X : Type} [AddCommGroup X] [Module ℂ X] {σ : L.H →* X ≃ₗ[ℂ] X}
    {e : K₂ ≃+* ℂ} {ρ π : Galois F →* GL (Fin 2) K₂}



namespace TracePrecision
local notation "O" => order (PadicAlgCl 2)
variable {W : Submodule ℂ (L.H → ℂ)} (c : ComplexConstituent J.points.diagonal.range W)
local notation "σ₀" => Shear.restrict (regular L.H ℂ) W c.stable
set_option maxHeartbeats 2400000

theorem unique (p : Pl) (ad : Admissible (σ₀)) {n : ℕ} {S T : Galois F → Residue n}
    (s : Interpolates Z.norms (σ₀) e n S) (t : Interpolates Z.norms (σ₀) e n T) : S = T := by
  have := nontrivial_constituent c
  have agree : ∀ᶠ v in cofinite, degreeOne v → S ((R).frob v) = T ((R).frob v) := by
    filter_upwards [NormalizedSatake.cofinite_unique J (smooth_constituent c) ad
      (restrict_simple c.stable c.simple) p,s.2.2,t.2.2] with v ex hs ht
    intro deg
    obtain ⟨P,hP,_⟩ := ex.2.2
    obtain ⟨a,ha,eq⟩ := hs deg P hP
    obtain ⟨b,hb,eq'⟩ := ht deg P hP
    have same : a = b := Subtype.ext (e.injective (ha.trans hb.symm))
    rw [eq,same,eq']
  funext g
  have near := (s.1.eventually_eq g).and (t.1.eventually_eq g)
  have exc := (mem_cofinite.mp agree).image below
  obtain ⟨w,⟨v,hv,out,conj⟩,hs,ht⟩ := (degree_one_dense F _ exc).inter_nhds_nonempty near
  have same : S ((R).frob v) = T ((R).frob v) :=
    of_not_not fun bad => out ⟨v,fun a => bad (a hv),rfl⟩
  exact hs.symm.trans ((s.2.1 _ _ conj).trans (same.trans ((t.2.1 _ _ conj).symm.trans ht)))

variable {T : ∀ n, Galois F → Residue n}

theorem lift (p : Pl) (hd : B.definite) (law : B.NormTheorem)
    (ad : Admissible (σ₀)) (it : ∀ n, Interpolates Z.norms (σ₀) e n (T n)) :
    ∃ t : Galois F → O, ∀ n g, reduce n (t g) = T n g := by
  have := nontrivial_constituent c
  obtain ⟨E,finite,bound⟩ := NormalizedSatake.finite_trace_span J c e p hd law ad
  have ex := NormalizedSatake.cofinite_unique J (smooth_constituent c) ad
    (restrict_simple c.stable c.simple) p
  have each (g : Galois F) : ∃ x : O, x.val ∈ E ∧ ∀ n, reduce n x = T n g := by
    apply solve E (fun n => T n g)
    intro u
    have near : ∀ᶠ y in 𝓝 g, ∀ n ∈ insert 0 u, T n y = T n g :=
      (eventually_all_finset _).mpr fun n _ => (it n).1.eventually_eq g
    have good := (ex.and bound).and
      ((eventually_all_finset (insert 0 u)).mpr (fun n _ => (it n).2.2))
    have exc := (mem_cofinite.mp good).image below
    obtain ⟨y,⟨v,hv,out,conj⟩,same⟩ := (degree_one_dense F _ exc).inter_nhds_nonempty near
    have ok := of_not_not (fun bad => out ⟨v,bad,rfl⟩)
    obtain ⟨⟨⟨_,_,P,hP,_⟩,span⟩,all⟩ := ok
    obtain ⟨x,hx,_⟩ := all 0 (Finset.mem_insert_self _ _) hv P hP
    refine ⟨x,?_,?_⟩
    · rw [← e.symm_apply_apply x.val,hx]
      exact span P hP
    intro n hn
    have mem : n ∈ insert 0 u := Finset.mem_insert_of_mem hn
    obtain ⟨b,hb,eq⟩ := all n mem hv P hP
    have val : x = b := Subtype.ext (e.injective (hx.trans hb.symm))
    exact (congrArg (reduce n) val).trans (eq.symm.trans
      (((it n).2.1 _ _ conj).symm.trans (same n mem)))
  choose t _ ht using each
  exact ⟨t,fun n g => ht g n⟩

end TracePrecision
end
end ACSP.LocalGroups
