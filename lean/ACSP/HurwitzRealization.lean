import ACSP.HurwitzFirstReduction

/-! # Equivariance of the arithmetic realization of level characters -/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion Words LevelSpace FiniteModel Sp Sp.Parameter.Depth CentralRestriction
noncomputable section
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous Sp.symplectic_topology
variable {S G : Type} [Group S] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {δ : S →* G} {U : OpenSubgroup G}
    {P : Type} [NontriviallyNormedField P] {O : Subring P}
    {F J : Type} [Field F] [Fintype F] [Group J] {N : Subgroup H}
    {R : Reduction N J} {C : CentralQuotient F J}
    {L : LinearLift R C} {π : Pˣ} {mem : π.val ∈ O} {D : Tower δ U (Fin 3) O}
local notation "Γ₀" => D.gamma mem 1
namespace FirstReduction
variable (M : FirstReduction L D mem)
variable {k : Type} [Field k]

def transport (k : Type) [Field k] : LevelSpace.Space k N →ₗ[k] LevelSpace.Space k (Γ₀) where
  toFun f := f.comp M.words.toMonoidHom.toAdditive
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [IsTopologicalGroup G] in
theorem transport_injective : Function.Injective (M.transport k) := by
  intro f h e
  apply AddMonoidHom.ext
  intro y
  obtain ⟨x,hx⟩ := M.words.surjective y.toMul
  change f (.ofMul y.toMul) = h (.ofMul y.toMul)
  rw [← hx]
  exact DFunLike.congr_fun e (.ofMul x)

variable [T2Space G] [TotallyDisconnectedSpace G] [Group.FG (ACSP.Arithmetic.lattice δ U)]
    [CharP k 2]
local notation "ρ₀" => D.representation k
local notation "B₀" => fixedSpace O (π.val^1) (ρ₀)

def realize (k : Type) [Field k] [CharP k 2] : LevelSpace.Space k N →ₗ[k] D.space k :=
  (D.realize mem 1 k).comp (M.transport k)

theorem realize_injective {r : ℕ} (unit : (r:k) ≠ 0)
    (small : ‖π.val‖ < 1) (dvd : (⟨π.val,mem⟩ : O) ∣ (r:O)) :
    Function.Injective (M.realize k) :=
  (D.realize_injective mem 1 unit small dvd (by decide)).comp M.transport_injective

theorem fixed (x : LevelSpace.Space k N) : M.realize k x ∈ (B₀) :=
  D.realize_mem mem 1 _

variable [N.Normal]

theorem intertwine (a : Linear) (x : LevelSpace.Space k N) :
    M.realize k (R.full k (cubic (L.q a),C.π (L.r a)) x) =
      D.turn mem 1 (M.φ a) (M.preserves a) k (M.realize k x) := by
  rw [← L.comm,R.full_apply]
  apply D.realize_turn mem 1 (M.φ a) (M.preserves a) (M.transport k x)
    (M.transport k (LevelSpace.action k N (L.q a) x))
  intro y
  change x (.ofMul (conjugate N (L.q a)⁻¹ (M.words y))) = x (.ofMul (M.words _))
  rw [← M.equivariant]
  rfl

end FirstReduction
end
end ACSP.Hurwitz.Arithmetic
