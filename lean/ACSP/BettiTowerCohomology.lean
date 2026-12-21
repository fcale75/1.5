import ACSP.AnalyticAdelicTower

/-! # Ordinary cohomology of a tower of spaces with right translations -/
namespace ACSP.Picard.Sim.Ball.DoubleCosets
open Singular LocalLevel CosetInduction Topology Filter LocalInertia Weil Generation ClassSet
noncomputable section
variable {Γ H R D I : Type} [Group Γ] [Group H] [TopologicalSpace H]
    [Group R] [TopologicalSpace R] [TopologicalSpace D] [MulAction Γ D]
    {t : ℕ} [Fact t.Prime]
local notation "G" => GroupAt ℚ_[t] I
attribute [local instance] BettiTower.top AdelicOrbit.top OrbitSpace.top

def BettiTower.functorial (T : BettiTower H) : Prop :=
  (∀ (K : CompactLevel H) (a : H) (h : K.permits K a), a ∈ K.group →
    T.shift K K a h = ContinuousMap.id _) ∧
  (∀ (J K L : CompactLevel H) (a b c : H) (h : J.permits K a) (j : L.permits J b)
    (p : L.permits K c), b*a = c → (T.shift J K a h).comp (T.shift L J b j) = T.shift L K c p)

variable (T : BettiTower H) (e : H ≃ₜ* R × GroupAt ℚ_[t] I)
    (U : OpenSubgroup R) (cp : IsCompact (U : Set R))
    {V W : LocalLevel t I} {a : GroupAt ℚ_[t] I}
local notation "K" V:max => levelAt e U cp V
local notation "g" a:max => localElement e a

def BettiTower.localMap (h : V.allows W a) :
    C(T.points (K V),T.points (K W)) :=
  T.shift _ _ (g a) (permits_local e U cp h)

def BettiTower.cohomology (law : T.functorial) (k : Type) [Field k] :
    LocalTower t I k (fun V => H1 (T.points (K V)) k) where
  pull h := pullback (T.localMap e U cp h) k
  fix := by
    intro V a h ha x
    have ha' : (g a) ∈ (K V).group := by
      change e (e.symm (1,a)) ∈ U.toSubgroup.prod V.group
      rw [e.apply_symm_apply]
      exact ⟨U.one_mem,ha⟩
    rw [BettiTower.localMap,law.1 _ _ _ ha',pull_identity]
  comp := by
    intro V W L a b c h j p eq x
    have E : (g b) * (g a) = g c := by rw [← map_mul,eq]
    simp only [BettiTower.localMap,pull_twice]
    rw [law.2 _ _ _ _ _ _ _ _ (permits_local e U cp p) E]

end
end ACSP.Picard.Sim.Ball.DoubleCosets
