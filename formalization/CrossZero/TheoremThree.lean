module

public import CrossZero.LoopScale

@[expose] public section

attribute [local instance 2000] CrossZero.QuadField.toEuclid._proof_2 CrossZero.UniformUpper._proof_1

/-! Theorem 3. The four coefficients are fixed for the whole
interval of B. The same three periodic images are tracked across
zero, from the upper saddle loop to the double first-return root.
The error bound ξ tends to zero uniformly on the whole diagram. -/
noncomputable section
open Set Filter Topology
namespace CrossZero
open Transition

def Theorem3 :=
  ∃ ρ > 0, ∃ k α b δ e i j ξ : ℕ → ℝ,
    Tendsto (fun n => (k n,α n,b n,δ n)) atTop (𝓝 0) ∧
    Tendsto e atTop (𝓝 0) ∧ Tendsto i atTop (𝓝 0) ∧ Tendsto j atTop (𝓝 0) ∧
    Tendsto ξ atTop (𝓝 0) ∧
    ∀ n, k n < 0 ∧ 0 < ξ n ∧
      (∀ B, Y B (k n) (α n) (b n) (δ n) - X_B B = Y 0 (k n) (α n) (b n) (δ n) - X_B 0) ∧
      ∃ L M U D S z, Scenario (line (k n) (α n) (b n) (δ n)) ρ (ξ n) (e n) (i n) (j n)
          L M U D S z ∧
        (∀ B ∈ Icc (-(e n)) (i n), N (Y B (k n) (α n) (b n) (δ n)) H ρ = 2) ∧
        (∀ B ∈ Ioo (i n) (j n), N (Y B (k n) (α n) (b n) (δ n)) H ρ = 3) ∧
        N (Y (j n) (k n) (α n) (b n) (δ n)) H ρ = 3 ∧
        (∀ B ∈ Ioc (j n) (e n), N (Y B (k n) (α n) (b n) (δ n)) H ρ = 1)

theorem theorem3 : Theorem3 := by
  obtain ⟨ρ,hρ,h⟩ := realizations
  obtain ⟨x,_,hx,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  let ξ n := min (ρ/2) (x n)
  have hn (n) : ξ n ∈ Ioo 0 ρ :=
    ⟨lt_min (half_pos hρ) (hx n),(min_le_left _ _).trans_lt (half_lt_self hρ)⟩
  have hξ := squeeze_zero (fun n => (hn n).1.le) (fun _ => min_le_right _ _) ht
  choose a δ e i j hd using fun n => h _ (hn n)
  have ha := squeeze_zero (fun n => (hd n).1.le) (fun n => (hd n).2.1.le) hξ
  have hδ := squeeze_zero (fun n => (hd n).2.2.1.le) (fun n => (hd n).2.2.2.1.le) hξ
  have he := squeeze_zero (fun n => (hd n).2.2.2.2.1.le) (fun n => (hd n).2.2.2.2.2.1.le) hξ
  have hb (n) := (hd n).2.2.2.2.2.2
  choose L M U D S z Hs using hb
  have hi := squeeze_zero (f := fun n => -(i n)) (fun n => (neg_pos.mpr (Hs n).birth.2).le)
    (fun n => (neg_lt.mp (Hs n).birth.1).le) he
  have hj := squeeze_zero (fun n => (Hs n).fold.1.le) (fun n => (Hs n).fold.2.le) he
  have hk : Tendsto (fun n => -(a n)^2) atTop (𝓝 0) := by simpa using (ha.pow 2).neg
  have hb' : Tendsto (fun n => -μ*a n) atTop (𝓝 0) := by simpa using ha.const_mul (-μ)
  refine ⟨ρ,hρ,fun n => -(a n)^2,a,fun n => -μ*a n,δ,e,i,j,ξ,
    hk.prodMk_nhds (ha.prodMk_nhds (hb'.prodMk_nhds hδ)),he,by simpa using hi.neg,hj,hξ,?_⟩
  intro n
  exact ⟨neg_neg_of_pos (sq_pos_of_pos (hd n).1),(hn n).1,fun _ => Y_sub_base _ _ _ _ _,
    L n,M n,U n,D n,S n,z n,Hs n,fun _ => (Hs n).left_count,fun _ => (Hs n).centre_count,
    (Hs n).fold_count,fun _ => (Hs n).right_count⟩

end CrossZero
