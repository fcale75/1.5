import ACSP.FreeQuotients
import ACSP.BettiInput

/-!
# The spectral theorem for the orbit spaces

Specify a single symmetric space with the rational action. The
cohomology module and the action at the auxiliary prime are now
defined by the quotients, without any choice of comparison maps.
-/
namespace ACSP.Picard.Sim
open Ball
noncomputable section

structure Domain (Γ : Type) [Group Γ] where
  D : Type
  [top : TopologicalSpace D]
  [paths : PathConnectedSpace D]
  [haus : T2Space D]
  [lc : LocallyCompactSpace D]
  [act : MulAction Γ D]
  [cont : ContinuousConstSMul Γ D]

attribute [instance] Domain.top Domain.paths Domain.haus Domain.lc Domain.act Domain.cont

variable {I T B k : Type} [Group T] [Group B] [Field k] {t : ℕ} [Fact t.Prime] [Finite I]
    {Γ : Subgroup B} (δ : Γ →* T) (r : B →* GroupAt ℚ_[t] I) (K : Subgroup T)

structure VanishingAt {A : ℕ → Type} [∀ n, AddCommGroup (A n)] [∀ n, Module k (A n)]
    (S : PullSystem t I k A) where
  W : Type
  Z : Type
  [groupW : Group W]
  [topW : TopologicalSpace W]
  [weil : IsTopologicalGroup W]
  [ringZ : CommRing Z]
  N : Subgroup W
  [normal : N.Normal]
  [cp : CompactSpace N]
  [td : TotallyDisconnectedSpace N]
  wild : ∀ H : OpenNormalSubgroup N, ∃ n : ℕ, H.toOpenSubgroup.toSubgroup.index = t^n
  hl : TowerVanishing Z S.rep N S.smooth

namespace Cosets

def QuotientVanishing (k : Type) [Field k] (D : Domain Γ) : Prop :=
  let _ : MulAction Γ (T ⧸ K) := left δ K
  ProperlyDiscontinuousSMul Γ (Copies (r.comp Γ.subtype) (T ⧸ K) D.D 0) ∧
    Nonempty (VanishingAt (Copies.cohomology (r.comp Γ.subtype) (T ⧸ K) D.D k))

variable {δ r K} {D : Domain Γ}

theorem QuotientVanishing.betti (v : QuotientVanishing δ r K k D) :
    Nonempty (BettiInput δ r K k) := by
  let _ : MulAction Γ (T ⧸ K) := left δ K
  obtain ⟨proper,⟨@⟨W,Z,_,_,_,_,N,_,_,_,wild,hl⟩⟩⟩ := v
  let S := Copies.cohomology (r.comp Γ.subtype) (T ⧸ K) D.D k
  refine ⟨{
    W := W, Z := Z, N := N, wild := wild, V := S.Limit,
    ρ := S.rep, sm := S.smooth, levels := ?_, hl := hl }⟩
  intro free
  let _ : ∀ q, ProperlyDiscontinuousSMul Γ (Copies (r.comp Γ.subtype) (T ⧸ K) D.D q) :=
    fun q => Copies.proper q
  let _ : ∀ q, IsCancelSMul Γ (Copies (r.comp Γ.subtype) (T ⧸ K) D.D q) :=
    fun q => free.cancel q (by infer_instance)
  exact Copies.levels (D := D.D)

end Cosets
end
end ACSP.Picard.Sim
