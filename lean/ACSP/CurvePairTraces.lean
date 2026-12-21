import ACSP.DualEvaluationFaithful
import ACSP.CurveNorm

/-! # Recovering both off-diagonal entries from four integer traces -/
namespace ACSP.Inversion.HamiltonCurve.Omega
open scoped Classical Quaternion
noncomputable section

def basisTest (g : ℍ[ℤ]) : Prop :=
  g = 1 ∨ g = ⟨0,1,0,0⟩ ∨ g = ⟨0,0,1,0⟩ ∨ g = ⟨0,0,0,1⟩

theorem basisTest.norm {g : ℍ[ℤ]} (h : basisTest g) : g * star g = 1 := by
  rcases h with rfl | rfl | rfl | rfl <;> ext <;> norm_num

theorem double_pair {A : Type} [Ring A] (q : QuaternionAlgebra.Basis A (-1:ℤ) 0 (-1)) (f z : A)
    (scalar : ∀ g : ℍ[ℤ], basisTest g → ∃ n : ℤ, f * q.liftHom g + q.liftHom (star g) * z = n) :
    ∃ u : ℍ[ℤ], q.liftHom u = f+f ∧ q.liftHom (star u) = z+z := by
  have aux (x : A) (h : ∃ n : ℤ, f * x + -x * z = n) : ∃ n : ℤ, x * z - f * x = n := by
    obtain ⟨n,hn⟩ := h
    refine ⟨-n,?_⟩
    rw [Int.cast_neg,← hn,neg_mul]
    abel
  obtain ⟨a,e⟩ := scalar 1 (.inl rfl)
  rw [star_one,map_one,mul_one,one_mul] at e
  obtain ⟨b,hi⟩ := aux q.i (by
    have h := scalar ⟨0,1,0,0⟩ (.inr (.inl rfl))
    rw [Trace.lift,Trace.lift] at h
    simpa [Trace.sum] using h)
  obtain ⟨c,hj⟩ := aux q.j (by
    have h := scalar ⟨0,0,1,0⟩ (.inr (.inr (.inl rfl)))
    rw [Trace.lift,Trace.lift] at h
    simpa [Trace.sum] using h)
  obtain ⟨d,hk⟩ := aux q.k (by
    have h := scalar ⟨0,0,0,1⟩ (.inr (.inr (.inr rfl)))
    rw [Trace.lift,Trace.lift] at h
    simpa [Trace.sum] using h)
  have eq := Trace.coord q e hi hj hk
  refine ⟨⟨a,b,c,d⟩,(Trace.lift _ _).trans eq.symm,?_⟩
  apply add_left_cancel (a := f + f)
  rw [add_add_add_comm f f z z,e,eq,Trace.lift]
  simp [Trace.sum]
  abel

end
end ACSP.Inversion.HamiltonCurve.Omega
