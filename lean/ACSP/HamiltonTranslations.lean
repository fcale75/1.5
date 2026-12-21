import ACSP.ThetaPair
import ACSP.OddIntegralRing
import ACSP.HamiltonTower

/-!
# Local data for Theorem A stated using lifts of translations

The geometric input gives the Heisenberg law, the conjugation
of translations, and the action at the initial level. The map
into coherent classes, its rational equivariance and the local
Weil action itself are deduced.
-/
namespace ACSP.Arithmetic.OddProduct
open Inversion Filter Topology Kernel Sp Sp.Parameter
attribute [local instance] symplectic_topology Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {R G k N Z I J Y : Type} [Group R] [Group G] [Field k]
    [AddCommGroup N] [Module k N] [AddCommGroup Z] [Module k Z]
    [AddCommGroup Y] [TopologicalSpace G] [IsTopologicalGroup G]
    {ρ : R →* G} {U : OpenSubgroup G} {D : Evaluation k N Z} {A : Inversion.Action D R}
    [Fintype I] [DecidableEq I] {P : J → Type} [∀ j, NontriviallyNormedField (P j)]
    {B : OddProduct U I P} {v : J} {V : Inversion.Cover k} {L : V.Square}
    {base : V.H → Y → Z} {r : A.Δ}
    [∀ j, CharZero (P j)]


structure TranslationData (A : Inversion.Action D R) (ρ : R →* G) (B : OddProduct U I P)
    (L : V.Square) (base : V.H → Y → Z) (r : A.Δ) (v : J) where
  loc : B.Local v
  ι : GroupSp I (P v) →* G
  level : Theta.Level ρ U (B.π v) ι r.val
  normal : ι.range.Normal
  central : Centrality (p ρ U).ker (p ρ U) ι.range
  integral : ∀ g ∈ U, ∀ a b, (B.π v g).val a b ∈ B.O v
  ψ : Multiplicative (P v) →* kˣ
  conductor : SelfDual (B.O v) ψ
  half : (2:P v)⁻¹ ∈ B.O v
  u : Vec I (P v) → Z ≃ₗ[k] Z
  law : Theta.Law (phase ψ) u
  lifts : Theta.Lifts A r level (B.O v) u
  mem : ∀ z y, base z y ∈ lifts.E
  fixed : ∀ z y, Theta.Fixed (Sp.Parameter.lattice (B.O v)) u (base z y)
  reflect : ∀ z, L.seq.Value V.onIdeal z 1 → ∀ y, A.classes r (base z y) = base z y
  l : ℕ
  decay : ‖(l:P v)‖ < 1
  nz : (l:k) ≠ 0

namespace TranslationData
variable (H : TranslationData A ρ B L base r v)

include H in
omit [AddCommGroup Y] [∀ j, CharZero (P j)] in
theorem ring : Sp.Parameter.Integral (B.O v) :=
  OddProduct.ring H.loc H.level H.integral

omit [AddCommGroup Y] [∀ j, CharZero (P j)] in
theorem lc : IsLocallyConstant (fun a : P v => H.ψ (.ofAdd a)) :=
  H.ring.constant H.conductor

omit [AddCommGroup Y] [∀ j, CharZero (P j)] in
theorem nt : ∃ t, H.ψ (.ofAdd t) ≠ 1 :=
  H.ring.nontrivial H.conductor

variable [∀ j, ProperSpace (P j)]

def φ : Test k I (P v) := (H.ring.exists_ball k I).choose

omit [AddCommGroup Y] [∀ j, CharZero (P j)] in
theorem ball : Ball (B.O v) H.φ := (H.ring.exists_ball k I).choose_spec

omit [AddCommGroup Y] [∀ j, CharZero (P j)] in
theorem datum : Datum (B.O v) H.lc H.φ := ⟨H.nt,H.conductor,H.half,H.ball⟩

def F (z : V.H) (y : Y) : Test k I (P v) →ₗ[k] Z :=
  (H.conductor.intertwiner H.lc H.half H.ball H.nt H.law (H.fixed z y)).exists.choose

omit [AddCommGroup Y] in
theorem common (z : V.H) (y : Y) : H.F z y H.φ = base z y :=
  (H.conductor.intertwiner H.lc H.half H.ball H.nt H.law (H.fixed z y)).exists.choose_spec.1

omit [AddCommGroup Y] in
theorem int (z : V.H) (y : Y) : Theta.Intertwines (op H.lc) H.u (H.F z y) :=
  (H.conductor.intertwiner H.lc H.half H.ball H.nt H.law (H.fixed z y)).exists.choose_spec.2

variable [CharP k 2]

def ω := H.datum.weil B.axis

omit [AddCommGroup Y] in
theorem cov : Covariant H.lc H.ω := H.datum.covariance B.axis

def W : Weil.Model (P v) (I → P v) H.ω :=
  H.cov.model H.nt B.axis H.ball.one H.ball.reflect

omit [AddCommGroup Y] in
theorem eval (f : Test k I (P v)) : H.W.val f = f.val := rfl

omit [AddCommGroup Y] in
theorem spherical (g : GroupSp I (P v)) (h : ∀ a b, g.val a b ∈ B.O v) :
    H.ω g H.φ = H.φ := H.cov.spherical H.nt H.conductor H.half H.ball g h

def place (dense : DenseRange ρ) : AtPlace A ρ B L base v where
  loc := H.loc
  ι := H.ι
  ct := H.level.ct
  normal := H.normal
  central := H.central
  ψ := H.ψ
  lc := H.lc
  nt := H.nt
  ω := H.ω
  cov := H.cov
  W := H.W
  φ := H.φ
  one := H.ball.one
  eval := H.eval _
  even := H.ball.even H.W H.eval
  spherical := H.spherical
  F := H.F
  common := H.common
  factor z e y := H.lifts.factor dense B.axis H.cov
    (cyclic H.lc H.nt (fun h => zero_ne_one (h ▸ H.ball.one)))
    (H.conductor.fixed H.lc H.half H.ball)
    (fun g hg => H.spherical _ (H.integral g hg))
    (H.cov.smooth H.nt B.axis H.conductor H.half H.ball) (H.int z y)
    (by rw [H.common]; exact H.mem z y) (by rw [H.common]; exact H.reflect z e y)
  projection _ _ _ := rfl
  l := H.l
  decay := H.decay
  nz := H.nz

omit [AddCommGroup Y] in
theorem pair (z : V.H) (y : Y) (a : P v) :
    H.F z y (H.W.difference (S H.lc (ReflectionRoot.shift B.axis a) 0 H.φ)) =
      H.u (ReflectionRoot.shift B.axis a) (base z y) +
        H.u (-(ReflectionRoot.shift B.axis a)) (base z y) := by
  exact (H.ball.pair H.W H.eval (H.int z y) B.axis a).trans (by rw [H.common])

include H in
omit [AddCommGroup Y] in
/-- Every reduced character in the occurrence statement actually
has a unique Weil action, and this action is smooth. -/
theorem realize [∀ j, IsUltrametricDist (P j)] {S : Type} [CommRing S] [IsDomain S]
    (σ : S →+* k) (χ : Multiplicative (P v) →* Sˣ)
    (smooth : IsLocallyConstant (fun x : P v => χ (.ofAdd x)))
    (nt : ∃ t, χ (.ofAdd t) ≠ 1) :
    ∃! ν : GroupSp I (P v) →* Test k I (P v) ≃ₗ[k] Test k I (P v),
      Covariant (reduce_lc σ smooth) ν ∧ ∀ f, IsLocallyConstant (fun g => ν g f) := by
  have n := reduce_ne σ H.decay H.nz smooth nt
  obtain ⟨c,rel⟩ := parameter H.lc H.nt (reduce_lc σ smooth) n
  have cov := H.cov.rescale (lc' := reduce_lc σ smooth) c rel
  exact ⟨_,⟨cov,fun f => (H.datum.smooth B.axis f).comp_continuous (continuous_change c)⟩,
    fun _ h => h.1.unique cov n H.φ H.ball.one⟩

end TranslationData
end
end ACSP.Arithmetic.OddProduct
