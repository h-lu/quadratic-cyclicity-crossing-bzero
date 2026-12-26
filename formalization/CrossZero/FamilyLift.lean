module

public import CrossZero.SaddleGraph

@[expose] public section

/-! A family represented by a smooth function of converging parameters
and one time variable. Different families may use different parameters. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Saddle
variable {ι : Type*} {F : Filter ι} {n m : ℕ}
  {f g : ι → ℝ → ℝ} {x y : ℝ}

inductive Lift (F : Filter ι) (n : ℕ) : (ι → ℝ → ℝ) → ℝ → Prop
  | mk {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P} {U : ι → P}
      {A : P × ℝ → ℝ} (h : Tendsto U F (𝓝 p)) (hc : ContDiffAt ℝ n A (p,0)) :
      Lift F n (fun i t => A (U i,t)) (A (p,0))

namespace Lift

lemma of_limit {u : ι → ℝ} (h : Tendsto u F (𝓝 x)) : Lift F n (fun i _ => u i) x :=
  mk h (A := @Prod.fst ℝ ℝ) contDiffAt_fst

lemma const (x : ℝ) : Lift F n (fun _ _ => x) x := of_limit tendsto_const_nhds

lemma time : Lift F n (fun _ t => t) 0 := mk (U := fun _ => (0:ℝ)) tendsto_const_nhds
  (A := @Prod.snd ℝ ℝ) contDiffAt_snd

lemma lower (h : Lift F n f x) (hm : m ≤ n) : Lift F m f x := by
  cases h with
  | mk ht hc => exact mk ht (hc.of_le (by exact_mod_cast hm))

lemma limit (h : Lift F n f x) :
    Tendsto (fun z : ι × ℝ => f z.1 z.2) (F ×ˢ 𝓝 0) (𝓝 x) := by
  cases h with
  | mk ht hc => exact hc.continuousAt.tendsto.comp ((ht.comp tendsto_fst).prodMk_nhds tendsto_snd)

lemma zero (h : Lift F n f x) : Tendsto (fun i => f i 0) F (𝓝 x) :=
  h.limit.comp (tendsto_id.prodMk tendsto_const_nhds)

lemma diff (h : Lift F (n+1) f x) :
    ∀ᶠ z : ι × ℝ in F ×ˢ 𝓝 0, HasDerivAt (f z.1) (deriv (f z.1) z.2) z.2 := by
  cases h with
  | mk ht hc =>
    filter_upwards [((ht.comp tendsto_fst).prodMk_nhds tendsto_snd).eventually
      (hc.eventually (by simp))] with z hz
    exact lastD_eq hz

lemma slope (h : Lift F (n+1) f x) : ∃ y, Lift F n (fun i => deriv (f i)) y := by
  cases h with
  | mk ht hc => exact ⟨_,mk ht (lastD_smooth hc)⟩

lemma comp₂ (h : Lift F n f x) (k : Lift F n g y) {R : ℝ × ℝ → ℝ}
    (hr : ContDiffAt ℝ n R (x,y)) : Lift F n (fun i t => R (f i t,g i t)) (R (x,y)) := by
  cases h with
  | @mk P _ _ p U A ht hc =>
    cases k with
    | @mk Q _ _ q V B ht' hc' =>
      let z := ((p,q),(0:ℝ))
      have hA := hc.comp z (f := fun w : (P × Q) × ℝ => (w.1.1,w.2))
        (contDiffAt_fst.fst.prodMk contDiffAt_snd)
      have hB := hc'.comp z (f := fun w : (P × Q) × ℝ => (w.1.2,w.2))
        (contDiffAt_fst.snd.prodMk contDiffAt_snd)
      exact mk (ht.prodMk_nhds ht') (hr.comp z (hA.prodMk hB))

lemma add (h : Lift F n f x) (k : Lift F n g y) :
    Lift F n (fun i t => f i t + g i t) (x+y) :=
  h.comp₂ k (R := fun p => p.1+p.2) (contDiffAt_fst.add contDiffAt_snd)

lemma sub (h : Lift F n f x) (k : Lift F n g y) :
    Lift F n (fun i t => f i t - g i t) (x-y) :=
  h.comp₂ k (R := fun p => p.1-p.2) (contDiffAt_fst.sub contDiffAt_snd)

lemma mul (h : Lift F n f x) (k : Lift F n g y) :
    Lift F n (fun i t => f i t * g i t) (x*y) :=
  h.comp₂ k (R := fun p => p.1*p.2) (contDiffAt_fst.mul contDiffAt_snd)

lemma div (h : Lift F n f x) (k : Lift F n g y) (hy : y ≠ 0) :
    Lift F n (fun i t => f i t / g i t) (x/y) :=
  h.comp₂ k (R := fun p => p.1/p.2) (contDiffAt_fst.div contDiffAt_snd hy)

end Lift
end CrossZero.Saddle
