import ACSP.SwanReduction

/-! # Characteristic polynomials of a stable lattice modulo the maximal ideal -/
namespace ACSP.Hecke
open Matrix OddDivision _root_.ACSP.Hecke.Wild Filter Topology
noncomputable section
local notation "K" => PadicAlgCl 2
local notation "O" => order (PadicAlgCl 2)
variable {G k : Type} [Group G] [TopologicalSpace G] [Field k]
    {ρ : G →* GL (Fin 2) (PadicAlgCl 2)} (M : IntegralModel ρ)
    (π : order (PadicAlgCl 2) →+* k)

def IntegralModel.modRep : G →* GL (Fin 2) k :=
  (GeneralLinearGroup.map π).comp M.τ

theorem IntegralModel.det (g : G) : ((M.τ g).val.det).val = (ρ g).val.det := by
  have h := congrArg Matrix.det (M.conj g)
  rw [← RingHom.map_det,Units.val_mul,Units.val_mul,
    det_mul,det_mul,mul_comm _ (ρ g).val.det,mul_assoc,← det_mul,Units.inv_mul,det_one,mul_one] at h
  exact h

theorem IntegralModel.reduces (g : G) : ReducesPolynomial π (ρ g) (M.modRep π g) := by
  refine ⟨⟨_,M.trace g,?_⟩,⟨_,M.det g,?_⟩⟩
  · rw [AddMonoidHom.map_trace]
    rfl
  rw [RingHom.map_det]
  rfl

variable [CharP k 2]

theorem IntegralModel.modRep_lc [IsTopologicalGroup G] : IsLocallyConstant (M.modRep π) := by
  apply smooth_of_near_one
  have near (i j : Fin 2) :
      ∀ᶠ g in 𝓝 (1:G), π ((M.τ g).val i j) = π ((M.τ 1).val i j) := by
    have op := (open_multiples (two_ne_zero : (2:O) ≠ 0)).preimage
      ((M.cont i j).sub (continuous_const (y := (M.τ 1).val i j)))
    have mem : (1 : G) ∈ {g | (2:O) ∣ (M.τ g).val i j - (M.τ 1).val i j} := by simp
    filter_upwards [op.mem_nhds mem] with g hg
    obtain ⟨x,hx⟩ := hg
    change (M.τ g).val i j - (M.τ 1).val i j = 2*x at hx
    apply sub_eq_zero.mp
    rw [← map_sub,hx,map_mul,map_ofNat,CharTwo.two_eq_zero,zero_mul]
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (near i))] with g hg
  rw [← map_one (M.modRep π)]
  exact Units.ext (Matrix.ext hg)

end
end ACSP.Hecke
