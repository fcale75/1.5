import ACSP.DepthProjection

/-! # Lattice cohomology is the principal fixed space at every positive depth -/
namespace ACSP.Sp.Parameter.Depth
open Kernel Levels Arithmetic
noncomputable section
variable {S G k : Type} [Group S] [Group G] [Field k] [TopologicalSpace G]
    [IsTopologicalGroup G]
    {δ : S →* G} {U : OpenSubgroup G} {W : Subgroup G}
variable {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P]
    {O : Subring P} {t : P}
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous Sp.symplectic_topology
namespace Tower
variable (D : Tower δ U I O)
local notation "Π" => Arithmetic.p δ U
local notation "E₀" => GroupOf δ U
variable {π : Pˣ} (mem : π.val ∈ O)
local notation "L" j:max => subgroup I D.int (O.pow_mem mem j) (pow_ne_zero j π.ne_zero)

def gamma (j : ℕ) := (D.atSubgroup (L j).toSubgroup).comap δ

omit [IsTopologicalGroup G] in
theorem member (j : ℕ) (x : S) :
    x ∈ D.gamma mem j ↔ δ x ∈ D.B ∧ Principal O (π.val^j) (D.place.proj (δ x)) := Iff.rfl

omit [IsTopologicalGroup G] in
theorem level_open (j : ℕ) : IsOpen (D.atSubgroup (L j).toSubgroup : Set G) :=
  D.B.isOpen.inter ((L j).isOpen.preimage D.cont)

omit [IsTopologicalGroup G] in
theorem level_le (j : ℕ) : D.atSubgroup (L j).toSubgroup ≤ U.toSubgroup := by
  intro g hg
  exact (D.initial g).mpr ⟨hg.1,integral_of_principal (O.pow_mem mem j) hg.2⟩

variable [Group.FG (Arithmetic.lattice δ U)]
theorem finite (j : ℕ) : FiniteDimensional k (Cohom (D.gamma mem j) k) :=
  finite_level D.compact (D.level_open mem j) (D.level_le mem j)

variable [T2Space G] [TotallyDisconnectedSpace G] [CharP k 2]
    [ProperSpace P] [TotallyDisconnectedSpace P]
    {r : ℕ} (small : ‖π.val‖ < 1) (dvd : (⟨π.val,mem⟩ : O) ∣ (r:O)) (unit : (r:k) ≠ 0)

include small dvd unit in
def comparison {j : ℕ} (pos : 0 < j) :
    Cohom (D.gamma mem j) k ≃ₗ[k] fixedSpace O (π.val^j) (D.representation k) := by
  have lim (a : L j) : Filter.Tendsto (fun n : ℕ => a^(r^n)) Filter.atTop (nhds 1) := by
    cases j with
    | zero => exact (lt_irrefl 0 pos).elim
    | succ m =>
      rw [tendsto_subtype_rng]
      exact principal_limit D.int dvd small (g := a.val) (m := m) a.property
  have b := arithmetic_equiv (δ := δ) (k := k) D.compact (D.level_open mem j) (D.level_le mem j)
  let c := Arithmetic.pull k (D.identify (L j).toSubgroup)
  refine (b.trans c).trans (LinearEquiv.ofBijective (restriction D.onto D.int
    (O.pow_mem mem j) (pow_ne_zero j π.ne_zero)) ⟨?_,?_⟩)
  · exact restriction_injective D.onto D.int _ _ D.projection.1 unit lim
  exact restriction_surjective D.onto D.int _ _ D.projection.1 unit lim D.projection.2

end Tower
end
end ACSP.Sp.Parameter.Depth
