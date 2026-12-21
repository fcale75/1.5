import ACSP.FirstPlace
import ACSP.SplitRestriction

/-!
# Restriction to the perpendicular, for all second places

Work with the two actual character quotients. The perpendicular
group acts by conjugation on its own quotient. Equivariance is
a consequence of the commuting square of completions. Smoothness
and the neighborhoods of the identity in the restricted product
give the integral fixed-vector condition.
-/
namespace ACSP.Sp.Line
open Balls Jacobi Matrix Filter Topology OddDivision Detection ClassSet Kernel Picard
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {G A T J : Type} [Group G] [TopologicalSpace G] [Group A]
    [TopologicalSpace A] [IsTopologicalGroup A] {p : A →* G}
    [Group T] [TopologicalSpace T]
    {P : J → Type} [∀ r, NontriviallyNormedField (P r)] [∀ r, CharZero (P r)]
    [∀ r, ProperSpace (P r)] [∀ r, TotallyDisconnectedSpace (P r)]
    {C : Counting J} {L : ∀ r, Local (Coeff 2) T (P r)} {Δ : Subgroup T}

structure Perpendicular (a : FirstPlace p 2) (onto : Function.Surjective p)
    (L : ∀ r, Local (Coeff 2) T (P r)) (Δ : Subgroup T) where
  H : Type
  B : Type
  [group : Group H]
  [top : TopologicalSpace H]
  [cont : IsTopologicalGroup H]
  [gb : Group B]
  [tb : TopologicalSpace B]
  q : H →* B
  surj : Function.Surjective q
  φ : H →* A
  η : B →* G
  ct : Continuous φ
  square : ∀ h, p (φ h) = η (q h)
  τ : T →* G
  cτ : Continuous τ
  rational : ∀ δ ∈ Δ, ∃ y, p y = τ δ ∧ ∀ h, Commute y (φ h)
  π : a.I → SL ℚ_[a.t] →* GroupSp (Fin 3) ℚ_[a.t]
  axis : ∀ l, ActsOnPair 2 (π l)
  i : a.I → SL ℚ_[a.t] →* T
  first : ∀ l g, (a.D l).incl (π l g) = τ (i l g)
  E : ∀ r, Factor (GroupSp (Fin 3) (P r)) G
  F : ∀ r, Factor (GroupSp (Fin 2) (P r)) B
  ce : ∀ r, Continuous (E r).part
  ei : ∀ r, Continuous (E r).incl
  de : ∀ l r h, (a.D l).proj ((E r).incl h) = 1
  ed : ∀ l r g, (E r).proj ((a.D l).incl g) = 1
  second : ∀ r g, (E r).incl ((L r).a g) = τ ((L r).i g)
  near : ∀ l r, Near (a.D l) (E r) (adelic (Coeff 2) onto (ker_inner p))
    (restrictX (Coeff 2) ct square)
  tests : ∀ l r, SplitTests Δ (i l) (L r).i (L r).ψ
    (a.weil.models.weil rfl _ (axis l)).Ω
  central : ∀ r, Centrality p.ker p (E r).incl.range
  centralH : ∀ r, Centrality q.ker q (F r).incl.range
  comm : ∀ y b, Commute (τ y) (η b)
  incl : ∀ r g, (E r).incl (extendPair 2 (P r) g) = η ((F r).incl g)
  integral : ∀ U ∈ 𝓝 (1 : G), ∀ᶠ r in cofinite,
    (∀ u ∈ (L r).d.O, (E r).incl ((L r).a (n u)) ∈ U) ∧
    (E r).incl ((L r).a (weyl (P r))) ∈ U ∧
    (E r).incl (dilateOthers (-1 : (P r)ˣ)) ∈ U

attribute [instance] Perpendicular.group Perpendicular.top Perpendicular.cont
  Perpendicular.gb Perpendicular.tb

variable {a : FirstPlace p 2} {onto : Function.Surjective p} [CompactSpace p.ker]
    (b : Perpendicular a onto L Δ)

include b in
theorem Perpendicular.spherical (op : IsOpenMap p) (x : X A p.ker (Coeff 2)) :
    ∀ᶠ r in cofinite, AxisFixed (L r).d.O (L r).a
      ((adelic (Coeff 2) onto (ker_inner p)).comp (b.E r).incl) x := by
  let ρ := adelic (Coeff 2) onto (ker_inner p)
  have h : {g | ρ g x = x} ∈ 𝓝 (1 : G) :=
    ((smooth_adelic onto op (ker_inner p) x).isOpen_fiber x).mem_nhds
      (show ρ 1 x = x from by rw [map_one]; rfl)
  exact b.integral _ h

set_option maxHeartbeats 1000000 in
include b in
theorem Perpendicular.ball (op : IsOpenMap p) (ex : a.Excludes onto)
    (cp : CompactClasses Δ) (many : C.Positive Set.univ)
    {x : X A p.ker (Coeff 2)} (nx : x ≠ 0) : HasBall C L Δ := by
  have : NeBot (𝓝[≠] (0 : ℚ_[a.t] × (ℚ_[a.t] × ℚ_[a.t]))) := by
    have tend : Tendsto (fun i : ℕ => ((a.t : ℚ_[a.t])^i,(0 : ℚ_[a.t] × ℚ_[a.t]))) atTop
        (𝓝[≠] (0 : ℚ_[a.t] × (ℚ_[a.t] × ℚ_[a.t]))) := by
      apply tendsto_inf.mpr
      refine ⟨(padic_lim a.t).prodMk_nhds tendsto_const_nhds,tendsto_principal.mpr ?_⟩
      exact Eventually.of_forall fun i e => pow_ne_zero i (padic_nz a.t) (congrArg Prod.fst e)
    exact tend.neBot
  let σ := adelic (Coeff 2) b.surj (ker_inner b.q)
  refine common_ball (ρ := adelic (Coeff 2) onto (ker_inner p)) (τ := b.τ)
    (res := restrictX (Coeff 2) b.ct b.square) a.d.D a.t (padic_nz a.t) a.nonzero
    (padic_lim a.t) a.factors a.D (fun _ => rfl) a.ct a.cd (a.fixed onto) ex
    (fun c => a.d.nz _ c.property) a.d.cover (a.weil.models.U rfl) (a.weil.models.origin rfl)
    b.π b.axis b.i b.first (fun l => a.weil.models.weil rfl _ (b.axis l))
    (smooth_adelic onto op (ker_inner p)) b.cτ ?_ cp b.E b.ce b.ei b.de b.ed
    L b.second b.near b.tests many (fun r => σ.comp (b.F r).incl)
    ?_ ?_ ?_ ?_ (b.spherical op) nx
  · intro δ h y
    obtain ⟨z,eq,comm⟩ := b.rational δ h
    rw [← eq]
    exact rational_fixed onto b.ct b.square z comm y
  · intro r
    have : Group.IsPerfect (GroupSp (Fin 3) (P r)) := Sp.perfect
    exact (b.E r).no_fixed onto (b.central r)
  · intro r y g
    rw [b.incl]
    exact b.comm _ _
  · intro r g y
    rw [b.incl]
    exact restrict_adelic onto b.surj b.ct b.square _ y
  · intro r
    have : Group.IsPerfect (GroupSp (Fin 2) (P r)) := Sp.perfect
    exact (b.F r).no_fixed b.surj (b.centralH r)

end
end ACSP.Sp.Line
