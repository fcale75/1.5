import ACSP.StandardIntertwiner

/-!
# Reading a change of basis over a matrix algebra

Read entry (0,s) of each coefficient of the change of basis.
The first index fixes the standard summand in the source. The
second chooses one of the two embeddings in the target.
-/
namespace ACSP.SplitUnitary
open Matrix Hermitian Hermitian.Form Module
open scoped Matrix
noncomputable section
variable {P D V : Type} [Field P] [Ring D] [AddCommGroup V] [Module D V] [Algebra P D]
local notation "M" => Matrix (Fin 3) (Fin 3) P
local notation "S" => SpecialLinearGroup (Fin 3) P
local notation "S₂" => SpecialLinearGroup (Fin 3) (P × P)

def side (P : Type) [Field P] (s : Fin 2) : P × P →+* P :=
  if s = 0 then RingHom.fst P P else RingHom.snd P P

variable (δ : D ≃ₐ[P] Two P) (b c : Basis (Fin 3) D V)
local notation "κ" => diagonalEmbedding δ

def readBlock (s : Fin 2) : M :=
  Matrix.of fun i j => δ (c.equivFun (b j) i) 0 s

theorem nonzero_block : ∃ s, readBlock δ b c s ≠ 0 := by
  by_contra! zero
  let e := κ (1,0)
  have he : e ≠ 0 := by
    intro h
    have eq : ((1,0) : P × P) = 0 := diagonalEmbedding_inj δ (h.trans (map_zero _).symm)
    exact one_ne_zero (congrArg Prod.fst eq)
  have kill : e • b 0 = 0 := by
    apply c.equivFun.injective
    rw [map_smul,map_zero c.equivFun]
    funext i
    change e * c.equivFun (b 0) i = 0
    apply δ.injective
    rw [map_mul,map_zero δ,diagonalEmbedding_apply]
    have z (s : Fin 2) : δ (c.equivFun (b 0) i) 0 s = 0 :=
      congrArg (fun A : M => A i 0) (zero s)
    ext r s
    fin_cases r <;> simp [Matrix.mul_apply,Fin.sum_univ_two,diagonalPair]
    exact z s
  have h := congrArg (fun x => b.equivFun x 0) kill
  exact he (by simpa using h)

omit [Algebra P D] in
theorem action_coordinate {K : Type} [CommRing K] (j : K →+* D) (X : SpecialLinearGroup (Fin 3) K)
    (x : V) (i : Fin 3) :
    c.equivFun (columnAction j c X x) i =
      ∑ l, c.equivFun x l * j (X.val i l) := by
  have eq : x = ∑ l, c.equivFun x l • c l := by
    rw [← c.equivFun_symm_apply,LinearEquiv.symm_apply_apply]
  conv_lhs => rw [eq]
  change c.equivFun (columnsMap j c X _) i = _
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,coordinate]

theorem read_intertwines (s : Fin 2) (X Y : S₂)
    (eq : columnAction κ b X = columnAction κ c Y) :
    readBlock δ b c s * (left X).val =
      (SpecialLinearGroup.map (side P s) Y).val * readBlock δ b c s := by
  ext i j
  have h := congrArg (fun T : V ≃ₗ[D] V => δ (c.equivFun (T (b j)) i) 0 s) eq
  change δ (c.equivFun (columnAction κ b X (b j)) i) 0 s =
    δ (c.equivFun (columnAction κ c Y (b j)) i) 0 s at h
  rw [columnAction_apply,action_coordinate] at h
  simp only [combine,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    map_mul,diagonalEmbedding_apply,Matrix.sum_apply] at h
  rw [Matrix.mul_apply,Matrix.mul_apply]
  change (∑ l, δ (c.equivFun (b l) i) 0 s * (X.val l j).1) =
    ∑ l, side P s (Y.val i l) * δ (c.equivFun (b j) l) 0 s
  fin_cases s <;> simpa [Matrix.mul_apply,Fin.sum_univ_two,diagonalPair,side,mul_comm] using h

theorem choose_side (G : GL (Fin 3) P)
    (all : ∀ X : S, ∃ Y : S₂, columnAction κ b (graph G X) = columnAction κ c Y) :
    ∃ (s : Fin 2) (C : GL (Fin 3) P), ∀ (X : S) (Y : S₂),
      columnAction κ b (graph G X) = columnAction κ c Y →
      SpecialLinearGroup.toGL X =
        MulAut.conj C (SpecialLinearGroup.toGL (SpecialLinearGroup.map (side P s) Y)) := by
  obtain ⟨s,nz⟩ := nonzero_block δ b c
  let B := readBlock δ b c s
  have eq (X : S) (Y : S₂) (e : columnAction κ b (graph G X) = columnAction κ c Y) :
      B * X.val = (SpecialLinearGroup.map (side P s) Y).val * B :=
    read_intertwines δ b c s (graph G X) Y e
  have det : B.det ≠ 0 := by
    apply invertible_intertwiner nz
    intro X
    obtain ⟨Y,h⟩ := all X
    exact ⟨_,eq X Y h⟩
  let U := GeneralLinearGroup.mkOfDetNeZero B det
  refine ⟨s,U⁻¹,fun X Y e => ?_⟩
  have aux : U * SpecialLinearGroup.toGL X =
      SpecialLinearGroup.toGL (SpecialLinearGroup.map (side P s) Y) * U := Units.ext (eq X Y e)
  rw [MulAut.conj_apply,inv_inv,mul_assoc,← aux,inv_mul_cancel_left]

omit [Algebra P D] in
theorem column_transport {K : Type} [CommRing K] (j : K →+* D) (T : V ≃ₗ[D] V)
    (X : SpecialLinearGroup (Fin 3) K) :
    columnAction j (b.map T) X = T * columnAction j b X * T⁻¹ := by
  apply LinearEquiv.toLinearMap_injective
  apply (b.map T).ext
  intro i
  change columnAction j (b.map T) X (b.map T i) = T (columnAction j b X (T.symm (b.map T i)))
  rw [columnAction_apply,Basis.map_apply,LinearEquiv.symm_apply_apply,columnAction_apply]
  simp only [combine,Basis.map_apply,map_sum,map_smul]

end
end ACSP.SplitUnitary
