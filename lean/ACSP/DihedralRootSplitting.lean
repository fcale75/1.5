import ACSP.DihedralRootShears

/-! # A splitting on one SL₂ splits the symplectic extension

The canonical upper unipotent lift is a commutator inside the plane.
Conjugating this commutator gives the lower lift as well. Hence both
lifts belong to any section of the plane, and the canonical diagonal
lifts multiply. The transvection argument then splits the full group.
-/
namespace ACSP.Sp
open Matrix Kernel Kernel.CircleExtension RankOne
open scoped Matrix commutatorElement
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] [CharZero K]
    {i : I} {f : SpecialLinearGroup (Fin 2) K →* GroupSp I K}
    (hf : ActsOnPair i f)
    [MeasurableSpace (GroupSp I K)] (c : localCocycles (GroupSp I K))

include hf in
theorem ActsOnPair.splits_extension
    (s : SpecialLinearGroup (Fin 2) K →* CircleExtension c) (hs : ∀ g, proj (s g) = f g) :
    ∃ σ : GroupSp I K →* CircleExtension c, ∀ z, proj (σ z) = z := by
  have comm (g z : CircleExtension c) (hg : proj g ∈ f.range) (hz : proj z ∈ f.range) :
      ⁅g,z⁆ ∈ s.range := by
    obtain ⟨a,ha⟩ := hg
    obtain ⟨b,hb⟩ := hz
    refine ⟨⁅a,b⁆,?_⟩
    rw [map_commutatorElement]
    exact commutator_lifts (central c) ((hs a).trans ha) ((hs b).trans hb)
  have weyl (a : Kˣ) : w i a ∈ f.range :=
    f.range.mul_mem (f.range.mul_mem (hf.x_mem _) (hf.y_mem _)) (hf.x_mem _)
  have tor : proj (T i c (twoUnit K)) ∈ f.range := by
    rw [proj_t]
    exact f.range.mul_mem (weyl _) (weyl _)
  have upper (t : K) : X i c t ∈ s.range := by
    rw [plane_comm]
    exact comm _ _ tor (by rw [proj_x]; exact hf.x_mem _)
  have lower (t : K) : Y i c t ∈ s.range := by
    have e := weyl_one_x i c (-t)
    rw [neg_neg] at e
    rw [← e,plane_comm,conjugate_commutatorElement]
    apply comm
    · rw [map_mul,map_mul,map_inv,proj_w]
      exact f.range.mul_mem (f.range.mul_mem (weyl _) tor) (f.range.inv_mem (weyl _))
    rw [map_mul,map_mul,map_inv,proj_w,proj_x]
    exact f.range.mul_mem (f.range.mul_mem (weyl _) (hf.x_mem _)) (f.range.inv_mem (weyl _))
  have Wmem (a : Kˣ) : W i c a ∈ s.range := by
    rw [w_eq]
    exact s.range.mul_mem (s.range.mul_mem (upper _) (lower _)) (upper _)
  have Tmem (a : Kˣ) : T i c a ∈ s.range := by
    rw [t_eq]
    exact s.range.mul_mem (Wmem _) (Wmem _)
  apply plane_splitting i c
  intro a b
  obtain ⟨g,hg⟩ := Tmem a
  obtain ⟨z,hz⟩ := Tmem b
  obtain ⟨k,hk⟩ := Tmem (a*b)
  rw [← hg,← hz,← hk,← map_mul]
  apply congrArg s
  apply hf.inj
  rw [← hs,← hs,map_mul,hg,hz,hk,map_mul,proj_t,proj_t,proj_t,h_mul]

end
end ACSP.Sp
