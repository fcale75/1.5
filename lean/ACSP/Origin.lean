import ACSP.Punctured

/-!
# Extension across the origin in Lemma 4.7

The input is uniformity on slices with one nonzero coordinate fixed.
Two overlapping slices suffice to join points near zero. The extension
is unique, hence linear in the original vector.
-/
namespace ACSP.Slices
open Filter Topology

abbrev Col (P : Type*) := Fin 3 → P
abbrev Off (P : Type*) [Zero P] := {v : Col P // v ≠ 0}

variable {P W : Type*} [Field P] [TopologicalSpace P]

def Uniform (f : Off P → W) : Prop :=
  ∃ B ∈ 𝓝 (0 : P), ∀ u v : Off P, (∀ i, u.val i ∈ B) → (∀ i, v.val i ∈ B) →
    ∀ i, u.val i ≠ 0 → u.val i = v.val i → f u = f v

theorem near_zero {f : Off P → W} (unif : Uniform f) {t : P} (nt : t ≠ 0)
    (lim : Tendsto (fun n : ℕ => t^n) atTop (𝓝 0)) :
    ∃ w : W, ∀ᶠ u : Col P in 𝓝 0, ∀ nu : u ≠ 0, f ⟨u,nu⟩ = w := by
  obtain ⟨B,nb,same⟩ := unif
  obtain ⟨n,mem⟩ := (lim.eventually (eventually_mem_set.mpr nb)).exists
  have ne := pow_ne_zero n nt
  let all : Off P := ⟨fun _ => t^n,fun h => ne (congrFun h 0)⟩
  refine ⟨f all,?_⟩
  have small : ∀ᶠ u : Col P in 𝓝 0, ∀ i, u i ∈ B :=
    eventually_all.mpr (fun i => ((continuous_apply i).tendsto (0 : Col P)).eventually
      (eventually_mem_set.mpr nb))
  filter_upwards [small] with u hu nu
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nu
  obtain ⟨j,hj⟩ := exists_ne i
  let v := fun k => if k = i then u k else t^n
  have e : v j = t^n := ite_eq_right hj
  have nv : v ≠ 0 := fun h => ne (e.symm.trans (congrFun h j))
  have hv (k) : v k ∈ B := by
    unfold v
    split
    · exact hu _
    · exact mem
  exact (same ⟨u,nu⟩ ⟨v,nv⟩ hu hv i hi (ite_eq_left rfl).symm).trans
    (same ⟨v,nv⟩ all hv (fun _ => mem) j (by change v j ≠ 0; rw [e]; exact ne) e)

theorem unique {f g : Col P → W} (hf : IsLocallyConstant f) (hg : IsLocallyConstant g)
    {t : P} (nt : t ≠ 0) (lim : Tendsto (fun n : ℕ => t^n) atTop (𝓝 0))
    (away : ∀ u : Col P, u ≠ 0 → f u = g u) : f = g := by
  ext u
  by_cases h : u = 0
  · subst u
    have diag : Tendsto (fun n : ℕ => fun _ : Fin 3 => t^n) atTop (𝓝 (0 : Col P)) :=
      tendsto_pi_nhds.mpr (fun _ => lim)
    obtain ⟨n,a,b⟩ := (diag.eventually (((IsLocallyConstant.iff_eventually_eq f).mp hf 0).and
      ((IsLocallyConstant.iff_eventually_eq g).mp hg 0))).exists
    exact a.symm.trans ((away _ (fun z => pow_ne_zero n nt (congrFun z 0))).trans b)
  exact away u h

variable [T1Space P]

theorem extend {f : Off P → W} (lc : IsLocallyConstant f) (unif : Uniform f)
    {t : P} (nt : t ≠ 0) (lim : Tendsto (fun n : ℕ => t^n) atTop (𝓝 0)) :
    ∃ g : Col P → W, IsLocallyConstant g ∧ ∀ u : Off P, g u.val = f u := by
  classical
  obtain ⟨w,near⟩ := near_zero unif nt lim
  let g := fun u : Col P => if h : u ≠ 0 then f ⟨u,h⟩ else w
  have eq (u : Off P) : g u.val = f u := by simp [g,u.property]
  refine ⟨g,?_,eq⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  intro u
  by_cases nu : u = 0
  · subst u
    filter_upwards [near] with v hv
    by_cases nv : v = 0
    · rw [nv]
    · simp [g,nv,hv]
  let U : Set (Col P) := {0}ᶜ
  have openU : IsOpen U := isOpen_compl_singleton
  have mem : u ∈ U := nu
  have same : ∀ᶠ v : U in 𝓝 (⟨u,mem⟩ : U), g v.val = g u := by
    filter_upwards [(IsLocallyConstant.iff_eventually_eq f).mp lc ⟨u,nu⟩] with v hv
    exact (eq v).trans (hv.trans (eq ⟨u,nu⟩).symm)
  have h := (eventually_nhds_subtype_iff U ⟨u,mem⟩ (fun v => g v = g u)).mp same
  rwa [nhdsWithin_eq_nhds.mpr (openU.mem_nhds mem)] at h

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]

theorem linear (f : Off P → V →ₗ[k] W)
    (lc : ∀ x, IsLocallyConstant (fun u => f u x)) (unif : ∀ x, Uniform (fun u => f u x))
    {t : P} (nt : t ≠ 0) (lim : Tendsto (fun n : ℕ => t^n) atTop (𝓝 0)) :
    ∃ g : V →ₗ[k] Col P → W, (∀ x, IsLocallyConstant (g x)) ∧
      ∀ x (u : Off P), g x u.val = f u x := by
  choose g smooth eq using fun x => extend (lc x) (unif x) nt lim
  refine ⟨{ toFun := g, map_add' := ?_, map_smul' := ?_ },smooth,eq⟩
  · intro x y
    apply unique (smooth _) ((smooth _).add (smooth _)) nt lim
    intro u nu
    exact (eq _ ⟨u,nu⟩).trans ((map_add (f ⟨u,nu⟩) x y).trans
      (congrArg₂ (· + ·) (eq x ⟨u,nu⟩).symm (eq y ⟨u,nu⟩).symm))
  · intro a x
    apply unique (smooth _) (show IsLocallyConstant (a • g x) from
      (smooth x).comp (fun v => a • v)) nt lim
    intro u nu
    exact (eq _ ⟨u,nu⟩).trans ((map_smul (f ⟨u,nu⟩) a x).trans
      (congrArg (a • ·) (eq x ⟨u,nu⟩).symm))

end ACSP.Slices

namespace ACSP.Sp
open Slices Filter Topology

variable {P k V : Type*} [Field P] [Field k] [AddCommGroup V] [Module k V]
    [TopologicalSpace P] [IsTopologicalRing P] [ContinuousInv₀ P] [T1Space P]
    {ψ : P → kˣ} (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    (ρ : GroupSp (Fin 3) P →* V ≃ₗ[k] V) (c : P)

theorem schwartz (O : Subring P) [CompactSpace O]
    (valuation : ∀ z : P, z ∈ O ∨ z⁻¹ ∈ O)
    (conductor : ∀ z, (∀ u : O, ψ (z * u.val) = 1) → z ∈ O)
    {t : P} (ht : t ≠ 0) (lim : Tendsto (fun m : ℕ => t^m) atTop (𝓝 0))
    (smooth : ∀ x : V, IsLocallyConstant (fun g => ρ g x)) (nc : c ≠ 0)
    (stab : StabTrivial add ρ c)
    (slices : ∀ x : V, Uniform (fun u : Off P => atPoint add ρ c u.val u.property x)) :
    ∃ g : V →ₗ[k] Col P → Fiber add ρ c,
      (∀ x, IsLocallyConstant (g x)) ∧
      (∀ x, IsCompact (Function.support (g x))) ∧
      ∀ x u (nu : u ≠ 0), g x u = atPoint add ρ c u nu x := by
  obtain ⟨g,lc,eq⟩ := linear (fun u : Off P => atPoint add ρ c u.val u.property)
    (fun x => local_constancy add ρ c x (smooth x) stab) slices ht lim
  refine ⟨g,lc,fun x => ?_,fun x u nu => eq x ⟨u,nu⟩⟩
  obtain ⟨K,cp,zero,bound⟩ := support add ρ c O valuation conductor ht lim x (smooth x) nc
  apply cp.of_isClosed_subset ((lc x).isOpen_fiber 0).isClosed_compl
  intro u hu
  by_cases h : u = 0
  · exact h.symm ▸ zero
  exact bound u h (fun z => hu ((eq x ⟨u,h⟩).trans z))

end ACSP.Sp
