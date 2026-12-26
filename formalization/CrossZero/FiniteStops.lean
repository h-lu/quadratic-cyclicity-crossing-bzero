module

public import CrossZero.FiniteCosts

@[expose] public section

/-! A single limiting zero of a slow polynomial forces the true
logarithmic test away from zero. This includes a double zero in
the interior of the slow interval. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc
open Horizontal
variable {n N : ℕ} {v c a k T M : ℝ} {p : Settings}
  {b : Chart (outer M) (n+1)} {w : Weight b (N+1)}
  {ι : Type*} {F : Filter ι} {z : ι → Zoom}

lemma left_ordinary (ho : OrdinaryAt p T) (hM : Fits M p.a p.k)
    (hz : Tendsto z F (𝓝 ((0:ℝ),p,T))) (f : Side w c v p.a p.k T)
    (hv : ∀ᶠ i in F, 0 < (z i).1 ∧ (z i).2.1.m = 1) :
    Tendsto (fun i => leftCost f (z i)) F (𝓝 (ordinaryValue (p,foot p.a p.k T))) := by
  obtain ⟨C,_,he⟩ := w.ordinary_near (Nat.succ_pos _) (Nat.succ_pos _)
    hM.1 hM.2.1 ho.2.1 ho.2.2 f.exit f.norm f.valid f.level
  have ht := hz.fst_nhds.prodMk_nhds (hz.snd_nhds.fst_nhds.prodMk_nhds (limit_left ho.2.1 hz f))
  have hu := w.finite_smooth (Nat.succ_pos _) (Nat.succ_pos _) ho.1 ho.2.1 ho.2.2
    f.exit f.norm (V := fixedV v) f.level.1 contDiffAt_const
  exact (w.ordinary_limits (C := C) (ε := f.ε) ho.2.1 ht hu.1 hu.2 (by
    filter_upwards [ht.eventually he,hv] with i hi hp
    exact hi hp.1 hp.2)).2

lemma right_ordinary (ho : OrdinaryAt p.flip T) (hM : Fits M p.a p.k)
    (hz : Tendsto z F (𝓝 ((0:ℝ),p,T))) (g : Side w c v (-p.a) p.k T)
    (hv : ∀ᶠ i in F, 0 < (z i).1 ∧ (z i).2.1.m = 1) :
    Tendsto (fun i => rightCost g (z i)) F (𝓝 (ordinaryValue (p.flip,foot (-p.a) p.k T))) := by
  have ht : Tendsto (fun i => revZ (z i)) F (𝓝 ((0:ℝ),p.flip,T)) :=
    ((revZ_c (s := 1)).continuous.tendsto _).comp hz
  have h := left_ordinary (p := p.flip) ho hM.neg ht g hv
  refine h.congr' (Eventually.of_forall fun i => ?_)
  change leftCost g (revZ (z i)) = rightCost g (z i)
  rw [leftCost_eq,rightCost_eq,revZ_zoom];rfl

lemma test_right_stop (hs : b.Slow c) (hM : Fits M p.a p.k)
    (hz : Tendsto z F (𝓝 ((0:ℝ),p,T))) (f : Side w c v p.a p.k T) (g : Side w c v (-p.a) p.k T)
    (hv : ∀ᶠ i in F, ValidZ c (z i)) (hm : ∀ᶠ i in F, (z i).2.1.m = 1)
    (ho : OrdinaryAt p T) {t : ℝ} (ht : foot (-p.a) p.k T ≤ t) (hp : quadratic p.flip t = 0) :
    Tendsto (fun i => testD c (z i)) F atTop := by
  have hl := left_ordinary ho hM hz f ((hv.mono fun _ h => h.1).and hm)
  have hr := right_stop ho.2.1 hs hz f g hv ((f.entrance.reg.foot_pos _).trans_le ht)
    (by rw [ho.1,one_mul];exact ht) (by rw [ho.1];norm_num) hp
  have hh := (hr.atTop_add hl.neg).atTop_add (flightRate_limit ho.2.1 hz f g)
  refine hh.congr' ?_
  filter_upwards [valid_pair ho.2.1 hz f g hv] with i hi
  rw [hi.test,sub_eq_add_neg]

lemma test_left_stop (hs : b.Slow c) (hM : Fits M p.a p.k)
    (hz : Tendsto z F (𝓝 ((0:ℝ),p,T))) (f : Side w c v p.a p.k T) (g : Side w c v (-p.a) p.k T)
    (hv : ∀ᶠ i in F, ValidZ c (z i)) (hm : ∀ᶠ i in F, (z i).2.1.m = 1)
    (ho : OrdinaryAt p.flip T) {t : ℝ} (ht : foot p.a p.k T ≤ t) (hp : quadratic p t = 0) :
    Tendsto (fun i => testD c (z i)) F atBot := by
  have hd : p.δ = 0 := by simpa using ho.2.1
  have h₁ : p.m = 1 := ho.1
  have hr := right_ordinary ho hM hz g ((hv.mono fun _ h => h.1).and hm)
  have hl := left_stop hd hs hz f g hv ((f.entrance.reg.foot_pos _).trans_le ht)
    (by rw [h₁,one_mul];exact ht) (by rw [h₁];norm_num) hp
  have hh := (hl.atTop_add hr.neg).atTop_add (flightRate_limit hd hz f g).neg
  refine tendsto_neg_atTop_iff.mp (hh.congr' ?_)
  filter_upwards [valid_pair hd hz f g hv] with i hi
  rw [hi.test]
  ring

end CrossZero.UpperArc
