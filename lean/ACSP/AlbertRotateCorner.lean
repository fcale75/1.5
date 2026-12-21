import ACSP.AlbertTracelessCorner

/-! # Diagonalizing a corner of nonzero trace by a rotation fixing the third point -/
namespace ACSP.Cayley.Double.Corner
open Hermitian Arithmetic NumberField IsDedekindDomain Module Entries
open scoped Matrix Quaternion
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
local notation "K" => v.adicCompletion F
variable {O : Type} [NormedEntries O] [NormedSpace (v.adicCompletion F) O] [StarRing O]
    [IsScalarTower (v.adicCompletion F) O O] [SMulCommClass (v.adicCompletion F) O O]
    [Nontrivial O] [FiniteDimensional (v.adicCompletion F) O]
    {d : (v.adicCompletion F)ˣ} {S : ScalarStar (v.adicCompletion F) O}
    (M : Composition (v.adicCompletion F) O) (dim : finrank (v.adicCompletion F) O = 8)
    (nd : M.Nondegenerate)
local notation "G" => automorphisms (weights d) S
local notation "J" => space (weights d) S
local notation "e" => (fun i : Fin 3 => (axisIn i 1 : J))
local notation "R" => Orthogonal.reflect (form M)

open Matrix Coordinates Topology Filter
open scoped Matrix.Norms.Elementwise
local notation "W" => weights d

include dim nd in
theorem rotate_to_scalar (x : K × O) {b : K} (nb : b ≠ 0) (len : form M x x = b^2) :
    ∃ (g : G) (c : K), c ≠ 0 ∧ g.val (e 2) = e 2 ∧
      g.val (block d S x) = block d S (c,0) := by
  let t : K × O := (b,0)
  have tt : form M t t = b^2 := by
    rw [form_self]
    simp [t,show M.norm 0 = 0 by simpa using M.norm_smul 0 0]
  obtain ⟨c,nc,ct,delta⟩ : ∃ c : K, c ≠ 0 ∧ form M (c,0) (c,0) = b^2 ∧
      form M (x-(c,0)) (x-(c,0)) ≠ 0 := by
    by_cases h : form M (x-t) (x-t) = 0
    · have plus : form M (x - -t) (x - -t) ≠ 0 := by
        have eq : form M (x - -t) (x - -t) + form M (x-t) (x-t) = 4*b^2 := by
          simp only [sub_neg_eq_add,map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,len,tt]
          ring
        rw [h,add_zero] at eq
        exact eq.trans_ne (mul_ne_zero (by norm_num) (pow_ne_zero _ nb))
      have neg : (-b,(0:O)) = -t := by simp [t]
      refine ⟨-b,neg_ne_zero.mpr nb,?_,by rw [neg]; exact plus⟩
      rw [neg,map_neg,map_neg,LinearMap.neg_apply,neg_neg,tt]
    exact ⟨b,nb,tt,h⟩
  let y := x - (c,0)
  obtain ⟨P,ha,hb⟩ := initial_plane v M dim nd
  obtain ⟨C,_,_⟩ := P.doubling dim nd ha hb
  obtain ⟨a,h⟩ := local_lengths v C M P.model ha hb _ delta
  let w : K × O := (0,C.incl a)
  have ww : form M w w = form M y y := by rw [form_self]; simpa [w,y] using h
  obtain ⟨g,_,act⟩ := local_rotation v M dim nd (⊤ : Subgroup G) (Subgroup.mem_top _)
    w y (ww.trans_ne delta) ww.symm
  have mov : g.val (block d S x) = block d S (c,0) := by
    have step : R y x = (c,0) := Orthogonal.carry_difference _ (form_symm M) (len.trans ct.symm) delta
    have perp : form M w (c,0) = 0 := by
      change 0*c + M.re (C.incl a * star 0) = 0
      simpa using scalar_re M 0
    rw [act,step,Orthogonal.reflect_apply,perp,mul_zero,zero_smul,sub_zero]
  have sqr := g.property (block d S x)
  rw [block_sq M,mov,block_sq M,len,ct,map_smul] at sqr
  have fixed := unit_fixed g
  rw [map_add,smul_right_injective J (pow_ne_zero _ nb) sqr] at fixed
  exact ⟨g,c,nc,add_left_cancel fixed,mov⟩

end
end ACSP.Cayley.Double.Corner

