import ACSP.RatioBasis

/-!
# Splitting at the auxiliary places using only traces

Suppose the local trace is α+β, with α(w) different from β(w).
Then w fixes both global lines. If g interchanged them, both g
and wg would have trace zero, forcing α(w)=β(w). This works
before any assertion of local semisimplicity.
-/
namespace ACSP.TwoLines
open Matrix Filter
open scoped Matrix
noncomputable section
variable {G k W : Type} [Group G] [Field k] [Group W] [TopologicalSpace G]
    {ρ : G →* GL (Fin 2) k} {B : GL (Fin 2) k} {ε : G →* Multiplicative (ZMod 2)}

theorem Sign.unramified (s : Sign (basisChange ρ B) ε) : ρ.ker ≤ ε.ker := by
  intro g hg
  apply MonoidHom.mem_ker.mpr
  apply (s.diag g).mpr
  have one : basisChange ρ B g = 1 := by
    rw [basisChange,MonoidHom.comp_apply,MonoidHom.mem_ker.mp hg,map_one]
  simp [fixes,one]

theorem Sign.trace_zero (s : Sign (basisChange ρ B) ε) {g : G} (ne : ε g ≠ 1) :
    (ρ g).val.trace = 0 := by
  obtain ⟨a,b⟩ := (s.anti g).mp ne
  rw [← trace_change B,trace_fin_two,a,b,add_zero]

variable [CharP k 2]

theorem Sign.local_split (s : Sign (basisChange ρ B) ε) (j : W →* G)
    (α β : W →* kˣ) (tr : ∀ g, (ρ (j g)).val.trace = (α g).val + (β g).val)
    {w : W} (reg : α w ≠ β w) (g : W) : ε (j g) = 1 := by
  have eq (x : W) (h : ε (j x) ≠ 1) : α x = β x := by
    apply Units.ext
    exact CharTwo.add_eq_zero.mp ((tr x).symm.trans (s.trace_zero h))
  have fixed : ε (j w) = 1 := by_contra fun h => reg (eq w h)
  by_contra ne
  have bad := eq (w*g) (by rw [map_mul,map_mul,fixed,one_mul]; exact ne)
  rw [map_mul,map_mul,eq g ne] at bad
  exact reg (mul_right_cancel bad)

structure LocalPair (ρ : G →* GL (Fin 2) k) (j : W →* G) where
  α : W →* kˣ
  β : W →* kˣ
  traces : ∀ g, (ρ (j g)).val.trace = (α g).val + (β g).val
  det : ∀ g, (ρ (j g)).val.det = (α g).val * (β g).val
  w : W
  reg : α w ≠ β w

def LocalPair.size {j : W →* G} (p : LocalPair ρ j) := orderOf (p.α p.w / p.β p.w)

theorem Sign.split (s : Sign (basisChange ρ B) ε) {j : W →* G}
    (p : LocalPair ρ j) (g : W) : ε (j g) = 1 :=
  s.local_split j p.α p.β p.traces p.reg g

end
end ACSP.TwoLines
