import ACSP.QuadraticRatio

/-!
# Large anticyclotomic characters

The character is defined on the kernel of the interchange character.
At the division place above two we only use two assertions. The
quadratic extension splits there, and the residual local trace is
identically zero. At the auxiliary place we retain the actual value
whose order was bounded below.
-/
namespace ACSP.TwoLines
open Matrix
open scoped Matrix
noncomputable section
variable {G W Y k : Type} [Group G] [Group W] [Group Y] [Field k] [TopologicalSpace G]
    {ρ : G →* GL (Fin 2) k} {ε : Quadratic G} {N : Subgroup G}
    {j : W →* G} {I : Subgroup W} {r : Y →* G} {d : ℕ}

def above (ε : Quadratic G) (j : W →* G) (split : ∀ g, ε (j g) = 1) : W →* ε.ker :=
  j.codRestrict ε.ker (fun g => MonoidHom.mem_ker.mpr (split g))

structure Anti (ε : Quadratic G) (N : Subgroup G) (r : Y →* G)
    (ξ : ε.ker →* kˣ) : Prop where
  lc : IsLocallyConstant ξ
  inv : ∀ g, ε g ≠ 1 → ∀ x : ε.ker, ξ (MulAut.conjNormal g x) = (ξ x)⁻¹
  unram : ∀ x : ε.ker, x.val ∈ N → ξ x = 1
  trivial : ∀ x : ε.ker, x.val ∈ r.range → ξ x = 1

theorem Large.character [CharP k 2] (L : Large ε N j I ρ d)
    (split : ∀ g, ε (j g) = 1)
    (tr : ∀ g, (ρ (r g)).val.trace = 0) :
    ∃ ξ : ε.ker →* kˣ, Anti ε N r ξ ∧ ∃ w ∈ I, d ≤ orderOf (ξ (above ε j split w)) := by
  let s := L.sign
  refine ⟨s.ratio,⟨s.ratio_lc (L.lc.comp (MulAut.conj L.B)),
    fun _ h => s.inverted h,?_,?_⟩,L.p.w,L.wild,?_⟩
  · intro x hx
    apply s.trivial_on_kernel
    rw [basisChange,MonoidHom.comp_apply,MonoidHom.mem_ker.mp (L.unram hx),map_one]
  · rintro x ⟨g,eq⟩
    apply s.trivial_on_trace
    rw [trace_change,← eq,tr]
  have eq : s.ratio (above ε j split L.p.w) = L.p.α L.p.w / L.p.β L.p.w := by
    apply Units.ext
    rw [s.ratio_val,Units.val_div_eq_div_val]
    change (basisChange ρ L.B (j L.p.w)).val 0 0 / (basisChange ρ L.B (j L.p.w)).val 1 1 = _
    rw [L.diag,diagonal_apply_eq,diagonal_apply_eq]
    rfl
  rw [eq]
  exact L.bound

def TraceZero (r : Y →* G) (ρ : G →* GL (Fin 2) k) : Prop :=
  ∀ g, (ρ (r g)).val.trace = 0

theorem Unbounded.character [CharP k 2]
    (many : Unbounded ε N j I (TraceZero (k := k) r)) (split : ∀ g, ε (j g) = 1) (d : ℕ) :
    ∃ ξ : ε.ker →* kˣ, Anti ε N r ξ ∧ ∃ w ∈ I, d ≤ orderOf (ξ (above ε j split w)) := by
  obtain ⟨ρ,tr,⟨L⟩⟩ := many d
  exact L.character split tr

end
end ACSP.TwoLines
