import ACSP.ProjectiveTrace

/-!
# The local parameter at an odd place

Here G is wild inertia and recip is the map to the local units by
inverse reciprocity. The determinant on G corresponds to the central
character. Its powers give the required smooth twists. A function
transforming by a character of the reduced norm needs no parameter.
-/
namespace ACSP.ClassSet
open Matrix Weil Hecke
noncomputable section
variable {G H A N K R : Type} [Group G] [Group H] [Group A] [TopologicalSpace A]
    [CommGroup N] [TopologicalSpace N] [Field K] [CommRing R]
    {j : H →* A} {ν : H →* N} {S : Set H}
    {recip : G →* N} {ρ : G →* GL (Fin 2) R}

omit [TopologicalSpace N] in
theorem depth_character {f : A → K} (lc : IsLocallyConstant f) (χ : N →* Kˣ)
    (eig : ∀ g, action K j g f = (χ (ν g)).val • f) :
    f ∈ twistedDepth j ν S K := by
  by_cases z : f = 0
  · rw [z]
    exact Submodule.zero_mem _
  let W := Submodule.span K {f}
  have mem : f ∈ W := Submodule.subset_span (Set.mem_singleton f)
  refine Submodule.subset_span ⟨W,mem,?_,?_,f,mem,z,lc,χ⁻¹,?_⟩
  · intro g y hy
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [map_smul,eig]
    exact W.smul_mem _ (W.smul_mem _ mem)
  · intro U sub _ ne
    obtain ⟨x,hx,nz⟩ := (Submodule.ne_bot_iff _).mp ne
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp (sub hx)
    have ha : a ≠ 0 := fun h => nz (by rw [h,zero_smul])
    have hf : f ∈ U := by simpa only [smul_smul,inv_mul_cancel₀ ha,one_smul] using U.smul_mem a⁻¹ hx
    exact le_antisymm sub (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hf))
  intro g _
  rw [eig,smul_smul,MonoidHom.inv_apply,Units.inv_mul,one_smul]

/-- The part of local Langlands used at the second place. In the
division case S is the group of principal units. In the split
case it is the principal matrix congruence subgroup. -/
structure LocalParameter (j : H →* A) (ν : H →* N) (S : Set H) (recip : G →* N)
    (W : Submodule K (A → K)) where
  stable : Stable (action K j) W
  irreducible : ∀ U ≤ W, Stable (action K j) U → U ≠ ⊥ → U = W
  smooth : ∀ f ∈ W, IsLocallyConstant f
  σ : G →* GL (Fin 2) K
  finite : Finite σ.range
  ω : N →* Kˣ
  lc : IsLocallyConstant ω
  determinant : ∀ g, (σ g).val.det = (ω (recip g)).val
  depth : ∀ χ : N →* Kˣ, IsLocallyConstant χ →
    (∀ g, (χ (recip g)).val • (σ g).val = 1) →
      ∃ v ∈ W, v ≠ 0 ∧ ∀ h ∈ S, (χ (ν h)).val • action K j h v = v

variable [CharZero K]
theorem LocalParameter.twisted {W : Submodule K (A → K)}
    (P : LocalParameter j ν S recip W) (i : R →+* K)
    (tr : ∀ g, (P.σ g).val.trace = i (ρ g).val.trace)
    (n : ℕ) (kill : ∀ g, GeneralLinearGroup.scalar _ (GeneralLinearGroup.det (ρ g) ^ n) *
      ρ g = 1) : W ≤ twistedDepth j ν S K := by
  have smooth : IsLocallyConstant (P.ω ^ n : N →* Kˣ) := P.lc.comp (fun x => x^n)
  obtain ⟨v,hv,nz,fix⟩ := P.depth (P.ω ^ n) smooth (by
    intro g
    rw [MonoidHom.pow_apply,Units.val_pow_eq_pow_val,← P.determinant]
    exact Wild.twist_trivial i P.σ ρ P.finite tr n kill g)
  intro f hf
  exact Submodule.subset_span ⟨W,hf,P.stable,P.irreducible,v,hv,nz,P.smooth _ hv,P.ω ^ n,fix⟩

/-- At the second place the restriction of a global form may
involve several copies of the local representation. -/
def parameterSpace (j : H →* A) (ν : H →* N) (S : Set H) (recip : G →* N)
    (τ : G → K) : Submodule K (A → K) :=
  Submodule.span K {f |
    (IsLocallyConstant f ∧ ∃ χ : N →* Kˣ, ∀ g, action K j g f = (χ (ν g)).val • f) ∨
    ∃ W : Submodule K (A → K), f ∈ W ∧ ∃ P : LocalParameter j ν S recip W,
      ∀ g, (P.σ g).val.trace = τ g}

/-- In addition to the usual parameter comparison, allow a direct
implication from scalar wild inertia to depth zero up to a twist.
This second summand makes no use of the reciprocity map. -/
def matching (j : H →* A) (ν : H →* N) (S : Set H) (recip : G →* N)
    (τ : G → K) : Submodule K (A → K) :=
  parameterSpace j ν S recip τ ⊔ ⨅ _ : Wild.ScalarTrace τ, twistedDepth j ν S K

omit [CharZero K] in
theorem parameterSpace_le_matching {τ : G → K} :
    parameterSpace j ν S recip τ ≤ matching j ν S recip τ := le_sup_left

omit [CharZero K] in
theorem matching_of_scalar {τ : G → K} {f : A → K}
    (h : Wild.ScalarTrace τ → f ∈ twistedDepth j ν S K) :
    f ∈ matching j ν S recip τ :=
  (le_sup_right : _ ≤ matching j ν S recip τ) ((Submodule.mem_iInf _).mpr h)

theorem matching_twisted (i : R →+* K) (n : ℕ)
    (kill : ∀ g, GeneralLinearGroup.scalar _ (GeneralLinearGroup.det (ρ g) ^ n) *
      ρ g = 1) : matching j ν S recip (fun g => i (ρ g).val.trace) ≤ twistedDepth j ν S K := by
  refine sup_le ?_ (iInf_le _ (Wild.scalarTrace_of_twist i ρ n kill))
  apply Submodule.span_le.mpr
  rintro f (⟨lc,χ,eig⟩|⟨W,hf,P,tr⟩)
  · exact depth_character lc χ eig
  exact P.twisted i tr n kill hf

end
end ACSP.ClassSet
