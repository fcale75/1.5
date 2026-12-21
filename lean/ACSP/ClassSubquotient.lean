import ACSP.SmoothAdelic
import ACSP.LocalClassSimple

/-! # Turning a classical eigenvector into an automorphic subquotient

A function on a finite double quotient generates a smooth module for
the entire adelic group. Every irreducible quotient of this module
keeps the generator and all its linear relations among translates.
-/
namespace ACSP.ClassSet
open Weil Picard Generation Filter Topology
noncomputable section
variable {A K : Type} [Group A] [Field K] {Γ U : Subgroup A}
    {f : Classes Γ U → K}
local notation "T" => regular A K
local notation "x" => pullClass Γ U K f
variable (Q : SimpleQuotient (regular A K) (pullClass Γ U K f))

theorem pull_left (f : Classes Γ U → K) (γ : A) (hγ : γ ∈ Γ) (a : A) :
    pullClass Γ U K f (γ*a) = pullClass Γ U K f a :=
  congrArg f (DoubleCoset.eq.mpr ⟨γ,hγ,1,U.one_mem,by rw [mul_one]⟩).symm

theorem pull_fixed (f : Classes Γ U → K) (g : A) (hg : g ∈ U) :
    T g (pullClass Γ U K f) = pullClass Γ U K f := by
  funext a
  exact congrArg f (DoubleCoset.eq.mpr ⟨1,Γ.one_mem,g,hg,by rw [one_mul]; rfl⟩).symm

theorem left_cyclic (y : A → K) (hy : y ∈ cyclic T x) (γ : A) (hγ : γ ∈ Γ) (a : A) :
    y (γ*a) = y a := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨g,rfl⟩ := hz
    change x (γ*a*g) = x (a*g)
    rw [mul_assoc,pull_left f γ hγ]
  | zero => rfl
  | add y z _ _ h k => simp only [Pi.add_apply,h,k]
  | smul c y _ h => simp only [Pi.smul_apply,h]

section
variable [TopologicalSpace A] [IsTopologicalGroup A]

theorem smooth_cyclic (op : IsOpen (U : Set A)) (y : A → K) (hy : y ∈ cyclic T x) :
    IsLocallyConstant (fun g => T g y) := by
  have lc : IsLocallyConstant (fun g => T g x) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    have h : g⁻¹*g ∈ U := by rw [inv_mul_cancel]; exact U.one_mem
    filter_upwards [(continuous_const.mul continuous_id).continuousAt (op.mem_nhds h)] with a ha
    calc
      _ = T g (T (g⁻¹*a) x) := by rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel_left]
      _ = _ := by rw [pull_fixed f (g⁻¹*a) ha]
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨h,rfl⟩ := hz
    simp only [← LinearEquiv.mul_apply,← map_mul]
    exact lc.comp_continuous (continuous_id.mul continuous_const)
  | zero => simp only [map_zero]; exact IsLocallyConstant.const _
  | add y z _ _ h k => simp only [map_add]; exact h.add k
  | smul c y _ h => simp only [map_smul]; exact h.comp (fun v => c • v)

def occurrence (op : IsOpen (U : Set A)) : Occurrence Γ Q.σ where
  M := cyclic T x
  stable := orbit_stable T x
  left := left_cyclic
  smooth := smooth_cyclic op
  p := Q.N.mkQ
  onto := Q.N.mkQ_surjective
  intertwine := Q.act

end

def imageVector : (cyclic T x ⧸ Q.N) := Q.N.mkQ (generator T x)

theorem image_fixed (u : A) (hu : u ∈ U) : Q.σ u (imageVector Q) = imageVector Q := by
  rw [imageVector,Q.act]
  exact congrArg Q.N.mkQ (Subtype.ext (pull_fixed f u hu))

theorem image_hecke {S : Finset A} (rep : Representatives U S) {a : K}
    (eig : hecke K Γ U S f = a • f) :
    ∑ d ∈ S, Q.σ d (imageVector Q) = a • imageVector Q := by
  let z (d : A) : cyclic T x := ⟨T d x,orbit_stable T x d _ (generator T x).property⟩
  have e : ∑ d ∈ S, z d = a • generator T x := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    funext b
    rw [Finset.sum_apply]
    have r := congrFun eig (DoubleCoset.mk Γ U b)
    rw [hecke_apply rep] at r
    exact r
  calc
    _ = ∑ d ∈ S, Q.N.mkQ (z d) := Finset.sum_congr rfl fun d _ => Q.act d _
    _ = _ := by rw [← map_sum,e,map_smul]; rfl

theorem image_scalar {u : A} (norm : u ∈ Subgroup.normalizer (U : Set A))
    {c : K} (e : translate K Γ U u f = c • f) :
    Q.σ u (imageVector Q) = c • imageVector Q := by
  apply Q.eigen
  funext a
  exact (translate_apply norm f a).symm.trans (congrFun e (DoubleCoset.mk Γ U a))

theorem central_action {u : A} (cent : ∀ g, Commute u g)
    {c : K} (e : translate K Γ U u f = c • f) :
    ∀ v, Q.σ u v = c • v := by
  have h : u ∈ Subgroup.normalizer (U : Set A) := by
    apply Subgroup.mem_normalizer_iff''.mpr
    intro g
    rw [mul_assoc,← (cent g).eq,inv_mul_cancel_left]
  let Z : Submodule K (cyclic T x ⧸ Q.N) :=
    { carrier := {v | Q.σ u v = c • v}
      zero_mem' := by change Q.σ u 0 = c • (0 : cyclic T x ⧸ Q.N); rw [map_zero,smul_zero]
      add_mem' := fun {v w} hv hw => by
        change Q.σ u (v+w) = c • (v+w)
        rw [map_add,hv,hw,smul_add]
      smul_mem' := fun a v hv => by
        change Q.σ u (a • v) = c • a • v
        rw [map_smul,hv,smul_comm] }
  have st : Stable Q.σ Z := by
    intro g v hv
    change Q.σ u (Q.σ g v) = c • Q.σ g v
    rw [← LinearEquiv.mul_apply,← map_mul,(cent g).eq,map_mul,LinearEquiv.mul_apply,hv,map_smul]
  have nz : Z ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨imageVector Q,image_scalar Q h e,Q.nz⟩
  intro v
  change v ∈ Z
  rw [Q.irreducible Z st nz]
  exact Submodule.mem_top

end
end ACSP.ClassSet
