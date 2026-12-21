import ACSP.AdelicHeckeLevels

/-! # Complex uniformization independently of the coefficient and auxiliary primes -/
namespace ACSP.Picard.Sim.Ball.DoubleCosets
open Singular LocalLevel CosetInduction Topology Filter LocalInertia Weil Generation ClassSet
noncomputable section
variable {Γ H R D I : Type} [Group Γ] [Group H] [TopologicalSpace H]
    [Group R] [TopologicalSpace R] [TopologicalSpace D] [MulAction Γ D]
    {t : ℕ} [Fact t.Prime]
local notation "G" => GroupAt ℚ_[t] I

attribute [local instance] BettiTower.top AdelicOrbit.top OrbitSpace.top

structure Uniformizes (T : BettiTower H) (ι : Γ →* H)
    (D : Type) [TopologicalSpace D] [MulAction Γ D] where
  bound : OpenSubgroup H
  chart : ∀ K : CompactLevel H, K.group ≤ bound.toSubgroup → C(H × D,T.points K)
  quotient : ∀ K h, IsQuotientMap (chart K h)
  fibers : ∀ K h z w, chart K h z = chart K h w ↔
    ∃ (γ : Γ) (u : H), u ∈ K.group ∧ z.1 = ι γ * w.1 * u ∧ z.2 = γ • w.2
  equivariant : ∀ J K hJ hK a (ha : J.permits K a) x d,
    T.shift J K a ha (chart J hJ (x,d)) = chart K hK (x*a,d)

variable {T : BettiTower H} {ι : Γ →* H} (u : Uniformizes T ι D)

def Uniformizes.atLevel (K : CompactLevel H) (h : K.group ≤ u.bound.toSubgroup)
    {B : Subgroup H} (eq : K.group = B) : AdelicOrbit ι B D where
  points := T.points K
  uniformize := u.chart K h
  quotient := u.quotient K h
  fibers z w := by rw [u.fibers,eq]

variable (e : H ≃ₜ* R × GroupAt ℚ_[t] I) {δ : Γ →* R} {τ : Γ →* GroupAt ℚ_[t] I}
    (diag : ∀ γ, e (ι γ) = (δ.prod τ) γ)
    [IsTopologicalGroup R] [ContinuousConstSMul Γ D] {U : Subgroup R}

include diag in
theorem Uniformizes.translate {V W : LocalLevel t I} {a : G}
    (J K : CompactLevel H) (hJ : J.group ≤ u.bound.toSubgroup) (hK : K.group ≤ u.bound.toSubgroup)
    (eqJ : J.group = adelicLevel e U V) (eqK : K.group = adelicLevel e U W)
    (op : IsOpen (U : Set R)) (h : V.allows W a) {b : H} (hb : J.permits K b)
    (val : localElement e a = b) :
    ((u.atLevel J hJ eqJ).split e diag).translate ((u.atLevel K hK eqK).split e diag) op h =
      T.shift J K b hb := by
  apply DFunLike.coe_injective
  funext z
  obtain ⟨⟨x,d⟩,rfl⟩ := (u.quotient J hJ).surjective z
  have eq := AdelicOrbit.translate_point e diag
    (u.atLevel J hJ eqJ) (u.atLevel K hK eqK) op h x d
  change _ = u.chart K hK (x * localElement e a,d) at eq
  rw [val,← u.equivariant J K hJ hK b hb] at eq
  exact eq

variable [IsTopologicalGroup H] [Fintype I]

omit [ContinuousConstSMul Γ D] in
theorem Uniformizes.small_middle (K : CompactLevel H) (hK : K.group ≤ u.bound.toSubgroup)
    (b : H) : (K.middle b).group ≤ u.bound.toSubgroup :=
  fun x hx => hK (((K.mem_middle b x).mp hx).1)

variable (U₀ : OpenSubgroup R) (cp : IsCompact (U₀ : Set R)) (q : ℕ)
local notation "P" => LocalLevel.principal t I q
local notation "K" => levelAt e U₀ cp (LocalLevel.principal t I q)
local notation "g" a:max => localElement e a
variable (small : (levelAt e U₀ cp (LocalLevel.principal t I q)).group ≤ u.bound.toSubgroup)

def Uniformizes.baseOrbit (small : (K).group ≤ u.bound.toSubgroup) :
    AdelicOrbit ι (adelicLevel e U₀.toSubgroup (P)) D :=
  u.atLevel (K) small rfl

def Uniformizes.middleOrbit (small : (K).group ≤ u.bound.toSubgroup) (a : G) :
    AdelicOrbit ι (adelicLevel e U₀.toSubgroup (intersection q a)) D :=
  u.atLevel ((K).middle (g a)) (u.small_middle (K) small (g a)) (middle_eq e U₀ cp q a)

include diag in
theorem Uniformizes.left_map (a : G) :
    ((u.middleOrbit e U₀ cp q small a).split e diag).translate
      ((u.baseOrbit e U₀ cp q small).split e diag) U₀.isOpen (LocalLevel.refine (left_leg q a)) =
      T.left (K) (g a) :=
  u.translate e diag _ _ _ _ (middle_eq e U₀ cp q a) rfl U₀.isOpen
    (LocalLevel.refine (left_leg q a)) ((K).forget (g a)) (map_one (localElement e))

include diag in
theorem Uniformizes.right_map (a : G) :
    ((u.middleOrbit e U₀ cp q small a).split e diag).translate
      ((u.baseOrbit e U₀ cp q small).split e diag) U₀.isOpen (right_leg q a) =
      T.right (K) (g a) :=
  u.translate e diag _ _ _ _ (middle_eq e U₀ cp q a) rfl U₀.isOpen
    (right_leg q a) ((K).translate (g a)) rfl

end
end ACSP.Picard.Sim.Ball.DoubleCosets

