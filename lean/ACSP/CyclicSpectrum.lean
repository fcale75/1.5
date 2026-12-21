import ACSP.CyclicDifferences
import ACSP.ProjectiveForms

/-! # Removing the characters of the reduced norm from the comparison -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset Weil
open OddDivision Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {Γ : Subgroup L.H} {U V : OpenSubgroup L.H}
    {p : HeightOneSpectrum (𝓞 F)} {R : Reciprocity F}
    {D : Type} [NormedDivisionRing D] {r : L.Place Dˣ}
    {K : Type} [Field K] [CharZero K]
local notation "Y" => Classes Γ V.toSubgroup → K
local notation "K₂" => PadicAlgCl 2
local notation "S" => principalUnits D

local notation "Pl" => HeightOneSpectrum (𝓞 F)

local notation "C" => Classes Γ V.toSubgroup → K₂
local notation "O₂" => order K₂
variable [Fintype (Classes Γ V.toSubgroup)]
    (cv : IsCompact (V : Set L.H)) (div : DivisionLevel r.factor V.toSubgroup)
local notation "ω" => localAction Γ K₂ div.normalizes



variable {cv div} {d : Dˣ} {n : ℕ}
local notation "g₀" => r.factor.incl d
local notation "shift" => translate K₂ Γ V.toSubgroup g₀
local notation "Q₀" => N.primes V p r.v

def AdjustedForm (N : Norms (F := F) L) (R : Reciprocity F) (p : Pl)
    (r : L.Place Dˣ) (d : Dˣ) (n : ℕ) (b : O₂) (cv : IsCompact (V : Set L.H))
    (f : Classes Γ V.toSubgroup → K₂) : Prop :=
  ∃ ρ : Galois F →* GL (Fin 2) (order (PadicAlgCl 2)),
    (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧ R.inertia p ≤ ρ.ker ∧
    (∀ q : N.primes V p r.v, adjusted Γ V.toSubgroup (r.factor.incl d) n b.val
      (Norms.operator cv q).S f = ((ρ (R.frob q.val)).val.trace).val • f) ∧
    ((∀ w : R.wild r.v, ∃ c : O₂, (ρ w.val).val = c • (1 : Matrix (Fin 2) (Fin 2) (O₂))) →
      translate K₂ Γ V.toSubgroup (r.factor.incl d) f = f)

omit [Fintype (Classes Γ V.toSubgroup)] in
theorem AdjustedForm.fixed {f : C} (h : shift f = f) (b : O₂) :
    AdjustedForm N R p r d n b cv f := by
  refine ⟨1,fun _ _ => continuous_const,fun _ _ => MonoidHom.mem_ker.mpr rfl,
    fun q => ?_,fun _ => h⟩
  rw [adjusted_fixed h]
  have e : ((2 : O₂) : K₂) = 2 := by
    rw [← one_add_one_eq_two (R := O₂),Subring.coe_add,Subring.coe_one,one_add_one_eq_two]
  simp [e]

def MovingConstituents (N : Norms (F := F) L) (R : Reciprocity F) (Γ : Subgroup L.H)
    (p : Pl) (r : L.Place Dˣ) {V : OpenSubgroup L.H} [Fintype (Classes Γ V.toSubgroup)]
    (cv : IsCompact (V : Set L.H)) (div : DivisionLevel r.factor V.toSubgroup) : Prop :=
  ∀ (a : N.primes V p r.v → K₂) (W : Submodule K₂ (Classes Γ V.toSubgroup → K₂)),
    W ≤ cuspSpace N Γ cv a → W ≠ ⊥ →
    Stable (localAction Γ K₂ div.normalizes) W →
    (∀ Z ≤ W, Stable (localAction Γ K₂ div.normalizes) Z → Z ≠ ⊥ → Z = W) →
    (∃ f ∈ W, ∃ d ∈ principalUnits D, r.localNorm N d = 1 ∧
      localAction Γ K₂ div.normalizes d f ≠ f) →
    ∃ ρ : Galois F →* GL (Fin 2) K₂, (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
      R.inertia p ≤ ρ.ker ∧ (∀ q, a q = (ρ (R.frob q.val)).val.trace) ∧
      ¬ WildReciprocity.Scalar R r.v ρ

theorem ProjectiveConstituents.moving [IsUltrametricDist D]
    (h : ProjectiveConstituents N R Γ p r cv div) :
    MovingConstituents N R Γ p r cv div := by
  rintro a W sub ne stable irr ⟨f,hf,g,hg,one,moved⟩
  obtain ⟨ρ,ct,unr,tr,test⟩ := h a W sub ne stable irr
  refine ⟨ρ,ct,unr,tr,fun sc => ?_⟩
  obtain ⟨y,hy,nz,fix⟩ := test sc
  exact moved (fixed_norm_kernel (H := principalSubgroup D) (ν := r.localNorm N) stable irr
    (fun g _ hu => principal_conjugate g hu) hy nz fix f hf g hg one)

theorem MovingConstituents.adjusted_span
    (h : MovingConstituents N R Γ p r cv div)
    (sq : SquareFactors Γ) (hd : d ∈ principalUnits D) (nd : N.ν g₀ = 1)
    (odd : Odd n) (hn : g₀ ^ n ∈ V) {b : O₂} (ib : b * (n : O₂) = 1) :
    Submodule.span K₂ {f : C | AdjustedForm N R p r d n b cv f} = ⊤ := by
  have localOne : r.localNorm N d = 1 := by
    have e := congrArg (component r.v) nd
    rw [N.at_place,map_one] at e
    change N.n r.v ((L.factor r.v).proj ((L.factor r.v).incl (r.chart d))) = 1 at e
    rw [(L.factor r.v).left] at e
    exact e
  apply cyclic_span odd shift (translate_period (div.normalizes d) hn)
  · exact fun f hfix => Submodule.subset_span (AdjustedForm.fixed hfix b)
  apply Norms.separate (N := N) (p := p) (r := r.v) cv sq
  · rintro f ⟨χ,hχ⟩
    have hfix : shift f = f := by
      funext c
      rw [← out_eq' c,translate_apply (div.normalizes d),hχ,hχ,map_mul,nd,mul_one]
    rw [Submodule.mem_comap,LinearMap.sub_apply,LinearMap.id_apply,hfix,sub_self]
    exact Submodule.zero_mem _
  intro x _ orth a eig
  have := finite_action (Γ := Γ) (K := K₂) div.normalizes
  let Z := (Submodule.span K₂ {f : C | AdjustedForm N R p r d n b cv f}).comap (shift - LinearMap.id)
  suffices le : cuspSpace N Γ cv a ≤ Z from le ⟨orth,eig⟩
  apply finite_constituents (cusp_stable cv a sq div)
  intro W sub stable irr
  by_cases ne : W = ⊥
  · exact ne.le.trans bot_le
  unfold Z
  intro f hf
  rw [Submodule.mem_comap,LinearMap.sub_apply,LinearMap.id_apply]
  by_cases fx : shift f = f
  · rw [fx,sub_self]
    exact Submodule.zero_mem _
  obtain ⟨ρ,ct,unr,tr,test⟩ := h a W sub ne stable irr ⟨f,hf,d,hd,localOne,fx⟩
  let M := integralModel ρ ct
  apply Submodule.subset_span
  refine ⟨M.τ,M.cont,unr.trans M.kernel.ge,?_,?_⟩
  · intro q
    rw [M.trace,← tr]
    let H := Norms.operator cv q
    have reps := Representatives.of_double_coset H.element H.inside H.unique
    have away (z) (hz : z ∈ H.S) : z*g₀ = g₀*z :=
      H.away (L.disjoint q.property.second (r.chart d)) hz
    have inv := congrArg Subtype.val ib
    rw [Subring.coe_mul,Subring.coe_natCast,Subring.coe_one] at inv
    exact adjusted_difference reps (div.normalizes d) away hn inv ((sub hf).2 q)
  intro sc
  have sc' : WildReciprocity.Scalar R r.v ρ := by
    intro w
    obtain ⟨c,hc⟩ := sc w
    exact ⟨c.val,M.scalar_back _ hc⟩
  exact (test sc').elim

variable [IsUltrametricDist D]

theorem ProjectiveConstituents.adjusted_span
    (h : ProjectiveConstituents N R Γ p r cv div)
    (sq : SquareFactors Γ) (hd : d ∈ principalUnits D) (nd : N.ν g₀ = 1)
    (odd : Odd n) (hn : g₀ ^ n ∈ V) {b : O₂} (ib : b * (n : O₂) = 1) :
    Submodule.span K₂ {f : C | AdjustedForm N R p r d n b cv f} = ⊤ := by
  exact h.moving.adjusted_span sq hd nd odd hn ib

end
end ACSP.LocalGroups
