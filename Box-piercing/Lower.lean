module

public import Growth
public import Extension
public import PolynomialLabels

@[expose] public section
namespace BoxPiercing
open Filter Topology

private theorem fourths_sum_lt (x y z : ℕ) (hx : 4*x ≤ z) (hy : 4*y ≤ z) (hz : 0 < z) : x+y < z := by omega

private theorem overhead_le (u h : ℕ) (hh : 0 < h) : 1+u*h+1 ≤ (u+2)*h := by
  rw [Nat.add_mul]
  omega

private theorem coordinate_count {I A U : Type*} [Fintype I] [Fintype A] [Fintype U] [DecidableEq U] (m h : ℕ) :
    Fintype.card (TestCoordinate I (A × (Fin m → Fin h → Bool)) U (Fin h)) =
      Fintype.card I * (Fintype.card A * (2^h)^m) * (1+2*h)^Fintype.card U := by
  rw [testCoordinate_card,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Fintype.card_fin]
  ring

set_option maxHeartbeats 3000000 in
/-- Finite families giving the lower bound along a sequence with consecutive
logarithms asymptotically equal. The gap between exponents is controlled
by the freely chosen multiplier M. -/
theorem lower_progression (p M : ℕ) (hp : 0 < p) (hM : 0 < M) :
    ∃ c e H : ℕ, 0 < e ∧ 0 < H ∧ c = M*e ∧
      ∀ᶠ z : ℕ in atTop,
        let h := H*z
        let n := 2^(c*h^2)
        let d := 2^((c+5*e)*h^2)
        ∃ F : Set (Set (Fin d → ℝ)), F.Finite ∧
          (∀ B ∈ F, ∃ a b : Fin d → ℝ, a ≤ b ∧ B = Set.Icc a b) ∧
          (∀ G : Set (Set (Fin d → ℝ)), G ⊆ F → G.Pairwise Disjoint → G.ncard ≤ 2^(p-1)) ∧
          ∀ P : Finset (Fin d → ℝ), (∀ B ∈ F, ∃ x ∈ P, x ∈ B) →
            n^p ≤ P.card*d := by
  classical
  let a := 16384*p*M+4
  let q := 4*2^a
  let r := (2^a)^2
  let R := 2*r
  let e := 128*(R+1)
  let c := M*e
  let b0 := 4*p*c
  let s := b0*(2*R+1)
  let l := R*(R^2+R+1)+1
  let K := Fin s
  let τ := SlotType (K × Fin l) R
  let T := Fintype.card τ
  let U0 := 128*s+4096*b0
  let H := U0+2
  have he : 0 < e := by dsimp [e]; positivity
  have hc : 0 < c := Nat.mul_pos hM he
  have hb0 : 0 < b0 := by dsimp [b0]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  have hl : 0 < l := by dsimp [l]; positivity
  have hH : 0 < H := by dsimp [H]; omega
  have hK : Fintype.card K = s := Fintype.card_fin _
  have hT : 0 < T := by
    let u : τ := ⟨(⟨0,hs⟩,⟨0,hl⟩),∅,∅,by simp,by simp,by simp,by simp⟩
    exact Fintype.card_pos_iff.mpr ⟨u⟩
  letI : Nonempty τ := Fintype.card_pos_iff.mp hT
  refine ⟨c,e,H,he,hH,rfl,?_⟩
  filter_upwards [polynomial_overheads T s r p c H, eventually_ge_atTop (1:ℕ)] with z hz hz1
  dsimp only at hz ⊢
  let h := H*z
  let t := b0*h^2
  let I := τ × Fin t
  let NI := Fintype.card I
  let B := b0*h
  let E := e*h
  let n := 2^(c*h^2)
  let d := 2^((c+5*e)*h^2)
  let m := 1+2*e*h
  let U := MaskPosition K (2*h) 64 (2*B) 2048
  have hh : 0 < h := Nat.mul_pos hH (by omega)
  have hzH : z ≤ h := by dsimp [h]; exact Nat.le_mul_of_pos_left _ hH
  have hB : h ≤ B := by dsimp [B]; exact Nat.le_mul_of_pos_left _ hb0
  have ht : 0 < t := Nat.mul_pos hb0 (pow_pos hh _)
  have hNI : NI = T*t := by simp [NI,I,T]
  have hNI4 : 4 ≤ NI := by
    have ht4 : 4 ≤ t := by
      change 4 ≤ 4*p*c*h^2
      have hpow : 1 ≤ h^2 := Nat.one_le_pow _ _ hh
      calc
        4 = 4*1*1*1 := by decide
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp) hc) hpow
    rw [hNI]
    exact ht4.trans (Nat.le_mul_of_pos_left _ hT)
  have hK3 : 3 ≤ Fintype.card K := by
    rw [hK]
    change 3 ≤ b0*(2*R+1)
    have hR : 0 < R := by dsimp [R]; positivity
    exact (show 3 ≤ 2*R+1 by omega).trans (Nat.le_mul_of_pos_left _ hb0)
  have hU : Fintype.card U = 1+U0*h := by
    simp [U,MaskPosition,U0,hK,B]
    ring
  have hU_B : B ≤ Fintype.card U := by
    rw [hU]
    have hU0 : b0 ≤ U0 := by dsimp [U0]; omega
    exact (Nat.mul_le_mul_right _ hU0).trans (Nat.le_add_left _ _)
  change (T*t)^3 ≤ 2^z ∧ s*((T*t)^2)^r ≤ 2^z ∧ T*t ≤ 2^z ∧
    T+(t*(T*t)^2)^T ≤ 2^z ∧ (T*t)*(p*((T*t)+1)^p+1) ≤ 2^z ∧ 1+2*h ≤ 2^z at hz
  rw [←hNI] at hz
  -- Sample the private rows.
  let v : I → τ := Prod.fst
  let cl : K × Fin l → K := Prod.fst
  have hprivate := half_failure_bound ((2^NI)^64) ((2^NI-2^(NI-3))^64) h (NI^3)
    hh (hz.1.trans (Nat.pow_le_pow_right (by decide) hzH)) (private_count_numerical NI (by omega))
  obtain ⟨priv,hpriv⟩ := private_rows (I := I) 64 (2*h) h (by
    change NI^3*(2*h).choose h*(((2^NI-2^(NI-3))^64)^h*((2^NI)^64)^(2*h-h)) < ((2^NI)^64)^(2*h)
    have hpos : 0 < ((2^NI)^64)^(2*h) := by positivity
    omega)
  -- Sample the shared rows. The joint-event estimate gives one part in 256.
  let O := 2^Fintype.card K*q^NI
  let b := 2^Fintype.card K*q^(NI-4)*r*r
  let bHigh := 2^Fintype.card K*q^(NI-1)
  have hqr : q^2 = 16*r := by dsimp [q,r]; ring
  obtain ⟨hOb,hb,hglobalNum⟩ := global_count_numerical (Fintype.card K) NI q r hK3 hNI4 hqr
  change O = 256*b at hOb
  change b + _ ≤ _ at hb
  change 32*(O-b)^2048 ≤ O^2048 at hglobalNum
  have hlow := half_failure_bound (O^2048) ((O-b)^2048) B (s*(NI^2)^r)
    (by omega) (hz.2.1.trans (Nat.pow_le_pow_right (by decide) (hzH.trans hB))) hglobalNum
  have hOq : O = q*bHigh := by
    dsimp [O,bHigh]
    conv_lhs => rw [show NI = 1+(NI-1) by omega,pow_add,pow_one]
    ring
  have haE : 2+z+(2*B)*2048 ≤ a*E := by
    have heh : h ≤ e*h := Nat.le_mul_of_pos_left _ he
    have heh1 : 2+z ≤ 4*(e*h) := by omega
    calc
      _ ≤ 4*(e*h)+(2*B)*2048 := Nat.add_le_add_right heh1 _
      _ = _ := by dsimp [B,b0,c,a,E]; ring
  have huCount : 4*NI*2^((2*B)*2048) ≤ q^E := by
    calc
      _ ≤ 4*2^z*2^((2*B)*2048) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hz.2.2.1)
      _ = 2^(2+z+(2*B)*2048) := by rw [pow_add,pow_add]; norm_num
      _ ≤ 2^(a*E) := Nat.pow_le_pow_right (by decide) (by omega : 2+z+(2*B)*2048 ≤ a*E)
      _ = (2^a)^E := by rw [pow_mul]
      _ ≤ _ := Nat.pow_le_pow_left (by dsimp [q]; omega) _
  have hhigh := rare_event_bound O bHigh q NI ((2*B)*2048) E hOq huCount
  have hnumGlobal :
      Fintype.card K * (NI^2)^r * ((2*B).choose B *
        (((O-b)^2048)^B * (O^2048)^(2*B-B))) +
        NI * (((2*B)*2048).choose E * (bHigh^E * O^((2*B)*2048-E))) < O^((2*B)*2048) := by
    rw [hK]
    have hpow : (O^2048)^(2*B) = O^((2*B)*2048) := by rw [←pow_mul,Nat.mul_comm 2048 (2*B)]
    rw [hpow] at hlow
    apply fourths_sum_lt
    · simpa only [Nat.mul_assoc] using hlow
    · simpa only [Nat.mul_assoc] using hhigh
    · dsimp [O]; positivity
  obtain ⟨glob,hglobUpper,hglobLower⟩ := global_rows (I := I) (K := K)
    (⟨0,hq⟩ : Fin q) (fun i => i.1.a.1) r 2048 (2*B) B E b hb hnumGlobal
  obtain ⟨C,block,global,u0,hu0,hm0,hblocks,havoid,hpriv0,hglobalAvoid,hglobal0⟩ :=
    masks_from_rows v cl (⟨0,hq⟩ : Fin q) (2*h) 64 (2*B) 2048 h B r E
      priv glob (fun i j k hij hik hjk => by
        have H := hpriv i j k hij hik hjk
        rwa [show 2*h-h=h by omega] at H)
      (fun i => (hglobUpper i).le) (fun a M hM hp hd => by
        have H := hglobLower a M hM hp hd
        rwa [show 2*B-B=B by omega] at H)
  have hm : ∀ i, (C i).card ≤ m := by
    intro i
    have H := hm0 i
    change _ ≤ 1+2*e*h
    change _ ≤ 1+(R+1)*((2*h)*64)+e*h at H
    exact H.trans (by dsimp [e]; ring_nf; exact le_rfl)
  let Dtr := Distinguished v (fun i => i.1.a.1)
  have hregion := region_from_masks l R t r h B ht (by dsimp [l]; omega) (by dsimp [R]; omega)
    (by rw [hK]; change b0*h*(2*R+1) ≤ h*(b0*(2*R+1)); ring_nf; exact le_rfl)
    C block global hblocks havoid hpriv0 hglobalAvoid hglobal0
  -- Count locally compatible assignments, using the finite label alphabet.
  let V := Fin p → Fin n
  let A := Fin (n*p*(NI+1)^p+1)
  let Q := 2^h
  let Ω := 2^(h*Fintype.card U+NI)
  let bnd := Q^Fintype.card U*(T*2^(NI-t)) +
    2^NI*((t*NI^2)^T*Q^(Fintype.card U-B))
  let coordCount := NI*(Fintype.card A*Q^m)*(1+2*h)^Fintype.card U
  have hA : Fintype.card A = n*p*(NI+1)^p+1 := Fintype.card_fin _
  have hV : Fintype.card V = n^p := by simp [V]
  have hNI_t : t ≤ NI := by rw [hNI]; exact Nat.le_mul_of_pos_left _ hT
  have hBh : h*B = t := by dsimp [B,t]; ring
  have hΩ : Q^Fintype.card U*2^NI = Ω := by change (2^h)^Fintype.card U*2^NI = 2^(h*Fintype.card U+NI); rw [←pow_mul,←pow_add]
  have hbnd : bnd = (T+(t*NI^2)^T)*2^(h*Fintype.card U+NI-t) := by
    have hExp₁ : h*Fintype.card U+(NI-t)=h*Fintype.card U+NI-t := by omega
    have hExp₂ : NI+h*(Fintype.card U-B)=h*Fintype.card U+NI-t := by
      rw [Nat.mul_sub_left_distrib,hBh]
      have H : h*B ≤ h*Fintype.card U := Nat.mul_le_mul_left _ hU_B
      rw [hBh] at H
      omega
    dsimp [bnd,Q]
    rw [←pow_mul,←pow_mul]
    calc
      _ = T*(2^(h*Fintype.card U)*2^(NI-t)) + (t*NI^2)^T*(2^NI*2^(h*(Fintype.card U-B))) := by ring
      _ = _ := by rw [←pow_add,←pow_add,hExp₁,hExp₂,Nat.add_mul]
  have hVb : 2*Fintype.card V*bnd ≤ Ω := by
    rw [hV,hbnd]
    calc
      _ ≤ 2*n^p*(2^z*2^(h*Fintype.card U+NI-t)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hz.2.2.2.1)
      _ = 2^(1+c*h^2*p+z+(h*Fintype.card U+NI-t)) := by
        dsimp [n]; rw [←pow_mul,pow_add,pow_add,pow_add,pow_one]; ring
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by decide)
        change 1+c*h^2*p+z+(h*Fintype.card U+NI-t) ≤ h*Fintype.card U+NI
        have h₁ : 1+z ≤ 3*p*c*h^2 := by
          have hsq : h ≤ h^2 := by exact Nat.le_self_pow (by decide) _
          calc
            _ ≤ 3*h := by omega
            _ ≤ 3*h^2 := Nat.mul_le_mul_left _ hsq
            _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hc |>.trans (by
              calc
                3*c ≤ 3*c*p := Nat.le_mul_of_pos_right _ hp
                _ = 3*p*c := by ring))
        have h₂ : t = c*h^2*p + 3*p*c*h^2 := by dsimp [t,b0]; ring
        omega
  -- Dimension. The evaluation alphabet is n times a polynomial in h;
  -- all other subquadratic factors are absorbed by the spare exponent.
  have hn : 1 ≤ n := by exact Nat.one_le_pow _ _ (by decide)
  have hAp : NI*Fintype.card A ≤ n*2^z := by
    rw [hA]
    calc
      _ ≤ NI*(n*(p*(NI+1)^p+1)) := Nat.mul_le_mul_left _ (by
        rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc]
        exact Nat.add_le_add_left hn _)
      _ = n*(NI*(p*(NI+1)^p+1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hz.2.2.2.2.1
  have hUexp : z*(Fintype.card U+1) ≤ h^2 := by
    rw [hU]
    change z*(1+U0*h+1) ≤ h^2
    have hhh : 1 ≤ h := hh
    calc
      _ ≤ z*((U0+2)*h) := Nat.mul_le_mul_left _ (overhead_le U0 h hh)
      _ = h^2 := by
        rw [show h = (U0+2)*z by rfl]
        ring
  have hmexp : m*h ≤ (2*e+1)*h^2 := by
    dsimp [m]
    have hsq : h ≤ h^2 := Nat.le_self_pow (by decide) _
    calc
      _ = h + 2*e*h^2 := by ring
      _ ≤ h^2+2*e*h^2 := Nat.add_le_add_right hsq _
      _ = _ := by ring
  have hCoord : coordCount < d := by
    dsimp [coordCount]
    calc
      _ = (NI*Fintype.card A)*Q^m*(1+2*h)^Fintype.card U := by ring
      _ ≤ (n*2^z)*Q^m*(2^z)^Fintype.card U := Nat.mul_le_mul (Nat.mul_le_mul_right _ hAp) (Nat.pow_le_pow_left hz.2.2.2.2.2 _)
      _ = 2^(c*h^2+z+m*h+z*Fintype.card U) := by
        change (2^(c*h^2)*2^z)*(2^h)^m*(2^z)^Fintype.card U = _
        simp only [←pow_mul,←pow_add]
        congr 1
        ring
      _ ≤ 2^((c+4*e)*h^2) := by
        apply Nat.pow_le_pow_right (by decide)
        have hh' : h^2 ≤ e*h^2 := Nat.le_mul_of_pos_left _ he
        nlinarith only [hUexp,hmexp,hh']
      _ < d := Nat.pow_lt_pow_right (by decide) (by
        change (c+4*e)*h^2 < (c+5*e)*h^2
        exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hh _))
  -- Sample one auxiliary string and one vector of signs at each vertex,
  -- then extend the resulting family to the common dimension d.
  have hnum := sampling_numerical Ω bnd (Fintype.card V) d coordCount (by dsimp [Ω]; positivity) hVb hCoord
  have hsepAll : ∀ a b : V, (∀ i : I, finitePrimary hp i a = finitePrimary hp i b) → a = b := by
    intro a b he
    letI : DecidableEq I := Classical.decEq I
    apply finitePrimary_separate (I := I) hp a b Finset.univ
    · rw [Finset.card_univ]
      change p ≤ NI
      have hp' : p ≤ t := by
        change p ≤ 4*p*c*h^2
        calc
          p ≤ 4*p := by omega
          _ ≤ 4*p*c := Nat.le_mul_of_pos_right _ hc
          _ ≤ _ := Nat.le_mul_of_pos_right _ (pow_pos hh _)
      exact hp'.trans hNI_t
    · intro i _; exact he i
  letI : Nonempty (Fin h) := ⟨⟨0,hh⟩⟩
  obtain ⟨F,hF,hbox,hpack,hpierce⟩ := sampled_family (V := V) (K := τ) (U := U) (H := Fin h) (A := A)
    p t B m d hp ht hU_B C hm Dtr (finitePrimary hp)
    (distinguished_orient v (fun i => i.1.a.1))
    (finitePrimary_separate hp) hsepAll u0 (fun i j k _ => Finset.mem_inter.mpr ⟨hu0 j,hu0 k⟩)
    hregion (by
      simpa only [Fintype.card_fin,←hΩ] using hnum)
  let Coord := TestCoordinate I (A × (Fin m → Fin h → Bool)) U (Fin h)
  have hcCoord : Fintype.card Coord = coordCount := by
    exact coordinate_count m h
  let em : Coord ↪ Fin d := (Fintype.equivFin Coord).toEmbedding.trans
    (Fin.castLEEmb (by rw [hcCoord]; exact hCoord.le))
  obtain ⟨F',hF',hb',hp',hτ⟩ := extend_family em (2^(p-1)) (Fintype.card V) d F hF hbox hpack hpierce
  exact ⟨F',hF',hb',hp',fun P hP => by rw [←hV]; exact hτ P hP⟩

end BoxPiercing
