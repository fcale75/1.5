import ACSP.HurwitzHeckeTransfer
import ACSP.HurwitzSplitLower

/-! # The degree eigenvalue on the full even module and its coordinates

The correspondence is given by a finite-index subgroup U and a second
map from U to H preserving the reductions at two and p. Representatives
in N identify H/U with N/(N ∩ U). -/
namespace ACSP.Hurwitz.Hecke
open Words FiniteModel ACSP.Hurwitz.Arithmetic.ResiduePencil groupCohomology
open LevelSpace CentralRestriction
noncomputable section
variable {k G : Type} [Field k] [CharP k 2] [Group G] {N : Subgroup H} [N.Normal]
    (R : Reduction N G) (t : k) (root : t^2+t+1 = 0)
set_option maxHeartbeats 2800000

structure Compatible (U : Subgroup H) (φ : U →* H) : Prop where
  det : ∀ a : U, cubic (φ a) = cubic a.val
  odd : ∀ a : U, R.p (φ a) = R.p a.val
  two : ∀ a : U, matrix (t^2) (ACSP.Hurwitz.Arithmetic.squared_root t root) (φ a) =
    matrix (t^2) (ACSP.Hurwitz.Arithmetic.squared_root t root) a.val

variable {U : Subgroup H} (s : Reps U) (inside : ∀ x, s.r x ∈ N)
    (φ : U →* H) (ok : Compatible R t root U φ)

include inside ok in
omit [N.Normal] in
theorem stays (n : N) (x : H ⧸ U) : φ (s.step n x) ∈ N := by
  rw [R.mem,ok.det,ok.odd,← R.mem]
  exact N.mul_mem (N.inv_mem (inside _)) (N.mul_mem n.property (inside _))

def Eigen {W : Type} [AddCommGroup W] (f : N → W) : Prop :=
  ∀ (U : Subgroup H) [Fintype (H ⧸ U)] (s : Reps U) (inside : ∀ x, s.r x ∈ N)
    (φ : U →* H) (ok : Compatible R t root U φ) (n : N),
    (∑ x : H ⧸ U, f ⟨φ (s.step n x),stays R t root s inside φ ok n x⟩) =
      Fintype.card (H ⧸ U) • f n

omit [N.Normal] in
theorem Eigen.map {W W' : Type} [AddCommGroup W] [AddCommGroup W'] {f : N → W}
    (h : Eigen R t root f) (l : W →+ W') : Eigen R t root (l ∘ f) := by
  intro U _ s inside φ ok n
  simpa only [Function.comp_apply,map_sum,map_nsmul] using congrArg l (h U s inside φ ok n)

variable {F : Type} [Field F] [Fintype F]
    (C : CentralQuotient F G) (D : Formulas F k)
local notation "V" => R.coefficients (evenAction C D) (character t root)

theorem eigen (test : Detected (V) (evaluation F k))
    (f : equivariant (V) N) : Eigen R t root f.val := by
  obtain ⟨a⟩ := (R.twisted t (evenAction C D) root).twist_exists (LevelData.nontrivial root)
  let c := extend a.z a.central a.t f
  have hc : ∀ g h, c.val (g*h) = (V).ρ g (c.val h) + c.val g :=
    (mem_cocycles₁_iff _).mp c.property
  let e : (V) →ₗ[k] k := evaluation F k
  have scale (g) (v : V) : e ((V).ρ g v) = character t root g * e v := by
    revert v
    change ∀ v : Y F k, evaluation F k (character t root g • evenAction C D (R.p g) v) =
      character t root g * evaluation F k v
    intro v
    rw [map_smul,evaluation_invariant]
    rfl
  have law (g h) : e (c.val (g*h)) = character t root g * e (c.val h) + e (c.val g) := by
    rw [hc,map_add,scale]
  intro U ft s inside φ ok n
  have same (x : U) : (V).ρ (φ x) = (V).ρ x.val := by
    apply LinearMap.ext
    intro v
    change t^(cubic (φ x)).toAdd.val • evenAction C D (R.p (φ x)) (v : Y F k) =
      t^(cubic x.val).toAdd.val • evenAction C D (R.p x.val) (v : Y F k)
    rw [ok.det,ok.odd]
  have ev (x : U) : e (c.val (φ x)) = e (c.val x.val) :=
    factors t root (fun g => e (c.val g)) law (ok.two x) (ok.det x)
  have eq (x : N) : f.val x = c.val x.val :=
    (extend_apply a.z a.central a.t a.ne a.scalar f x).symm
  simp only [eq]
  exact s.degree inside (fun n hn => a.trivial ⟨n,hn⟩) φ same e test (character t root)
    scale c.val hc ev n

end
end ACSP.Hurwitz.Hecke
