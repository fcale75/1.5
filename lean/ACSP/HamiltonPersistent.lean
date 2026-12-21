import ACSP.HamiltonQuadraticTower
import ACSP.ProductAtLevels
import ACSP.PersistentClasses

/-! # Persistent mod-two classes and the product quotient in Theorem A -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open Matrix SplitUnitary Sp Sp.Parameter Kernel OddTower
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
attribute [local instance] OddProduct.symplectic_topology Kernel.conjugation Kernel.conjugation_continuous
variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] {B : QuaternionModel F D} {d : I → Fˣ}
    [CharZero D] {R : Type} [Group R] {k : Type} [Field k] [CharP k 2]
    {S : Choices B d} {i : I} {v : OddPlace F} {ρ : R →* (FiniteIsometries.groups B d).H}
local notation "L" => FiniteIsometries.groups B d
local notation "P" => FieldAt v

set_option maxHeartbeats 800000 in
theorem HamiltonAt.product (h : HamiltonAt S i v ρ k)
    (W : OpenSubgroup (L).H) (cw : IsCompact (W : Set (L).H)) :
    ∃ q : (congruence ρ W cw).ker →* Multiplicative (ℕ → ZMod 2),
      Continuous q ∧ Function.Surjective q := by
  obtain ⟨dense,fg,weil⟩ := h.atPlace
  obtain ⟨f,_,sur⟩ := weil.quadratic
  exact product_at_levels (S.compact_level i) dense _ sur W cw

set_option maxHeartbeats 520000 in
theorem HamiltonAt.persistent (h : HamiltonAt S i v ρ k) (r : ℕ) :
    let U := S.level i
    let w := (S.product i).w v
    let A := (S.tower i v).levels
    let δ := Levels.inclusion (lattice ρ U)
    let σ := ACSP.Arithmetic.atPlace ρ U (S.compact_level i) w
    ∃ n : ℕ, ∃ z : Fin r → A.Classes δ σ (ZMod 2) n,
      ∀ m (hm : n ≤ m), LinearIndependent (ZMod 2) (fun j => A.res δ σ (ZMod 2) n m hm (z j)) := by
  intro U w A δ σ
  obtain ⟨dense,fg,weil⟩ := h.atPlace
  obtain ⟨f,li,_⟩ := weil.quadratic
  let e := place_tower ρ U (S.compact_level i) w (ZMod 2) A dense
    ((S.product i).continuous_w v (S.place v).pr) ((S.product i).onto_w v)
  let π := (OddTower.project (k := ZMod 2) (p ρ U) (outside U w)).comp e.toLinearMap
  obtain ⟨n,z,_,hz⟩ := A.persistent δ σ π f li r
  exact ⟨n,z,fun m hm => (hz m hm).2⟩

theorem Conclusion.at_odd (h : Conclusion S i ρ k) (v : OddPlace F) :
    HamiltonAt S i v ρ k := by
  obtain ⟨dense,⟨fg,all⟩,inf⟩ := h
  exact ⟨⟨inf,fun _ => ⟨dense,⟨fg,all⟩,inf⟩⟩,dense,fg,all v⟩

end
end ACSP.Arithmetic.HamiltonSplit

