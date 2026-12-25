# Six isosceles maxima: checking the ratio bound, Yi's Theorem 1.4 and the passage from points to binary data

Repository `Javilop/erdos-503-isosceles`. Reviewed commit `032defe7a59eaf7b2c864ed7ee9c8a00eb49ba96` (22 Dec, CI run 51185811185). This is also the current head, and the only commit. EPAD row [eunven](https://erdosproblemaday.com/submission/eunven). We fetched the page on 25 Dec. It shows the review of 23 December (PARTIAL) and no later update.

**The 23 December review (PARTIAL).** The verdict reads:

> "We checked the new theorem by hand and found no error. The six exact values also rest on recent preprints that we read only at the statements used."

Its "Not checked" paragraph reads:

> "The values use the Larman–Rogers–Seidel theorem, a ratio bound of Bu and coauthors (arXiv:2610.40367) and Yi's reduction of isosceles sets to two-distance sets (arXiv:2611.05421, Corollary 1.5). The last two are preprints. The Lean files cover the finite sign obstruction and the arithmetic, not the passage from points to the binary data or these geometric inputs."

This guide addresses each of those three items. Paper line numbers refer to `paper.tex` at `032defe` (323 lines). Its hash matches `SHA256SUMS`. For the preprints we use these sources:

- **Yi.** H. Yi, *Isosceles sets and two-distance sets in Euclidean space*, arXiv:2611.05421v2. We cite results by Yi's own numbers. "src l." gives line numbers in the LaTeX source `isosceles.tex` of v2, as distributed by arXiv (899 lines).
- **Bu et al.** B. Bu, C.-Y. Lee, Y.-H. Sheng, M.-T. Tsai, H. Yi and W.-H. Yu, arXiv:2610.40367v1, Proposition 4.1.

**Summary of what we found:**
- **Bu et al. is no longer a dependency.**
  - The paper uses only the inequality γ²(N−1−d) ≤ (d+1)(N−1). §3 proves it in full in about fifteen lines. The proof is Bu et al.'s own eigenvalue argument.
  - Yi's Lemma 8.4 proves the same inequality by a second route.
  - In this multiplied-out form the inequality needs no hypothesis on γ.
  - It is exactly the Lean predicate `Isosceles.relative`.
- **Yi's Corollary 1.5 in d = 25, …, 45 needs only Yi's own self-contained arguments and published results.**
  - The corollary is Yi's Theorem 1.4 plus the theorem of Glazyrin and Yu. Theorem 1.4 is Theorems 1.6 and 1.7 together.
  - We read the whole proof path, item by item (§4). It uses Blokhuis 1984, Delsarte–Goethals–Seidel 1977 and Musin's lemma, whose short proof Yi includes.
  - It does not use Bu et al. or the values g(d). Yi says so at src l.160, and we confirmed it.
  - The Lean hypothesis `yi` in `Audit.isosceles` is Theorem 1.4 verbatim.
- **The passage from points to binary data (paper l.94–235): no gap.** We re-derived every step (§5). Each field of the Lean structure `Isosceles.Encoding` is matched to the lines of the paper that prove it.
- **No error found.** There are four wording suggestions (G1–G4 in §7). None affects correctness.

## 1. What the six values depend on

For d ∈ {25, 29, 33, 37, 41, 45}, write B_d = d(d+1)/2 and d = 2m+1, so m is even. The proof of Corollary 1 (l.239–258) has three links:

1. **Lower bound.** The B_d points e_i+e_j, together with their centroid, form an isosceles set (l.81–85). This is elementary, and EPAD accepted it.
2. **g(d) ≤ B_d+1.**
   - Take N = B_d+2 points with two distances. Larman–Rogers–Seidel (LRS) gives squared distances 2(k−1), 2k for some integer k ≥ 2.
   - The ratio bound leaves only k ∈ {2, 3}.
   - Then k(k−1) ≡ 2 (mod 4), and Theorem 1 excludes the set. EPAD checked Theorem 1 by hand.
3. **iso(d) = max{g(d), B_d+1}.** This is Yi's Corollary 1.5. It is Yi's Theorem 1.4, iso(d) = max{g(d), M(d)+1, M(d−1)+3}, with M(d) = B_d and M(d−1) = C(d,2) from Musin and Glazyrin–Yu.

Once §3 and §4 are accepted, the inputs are as follows.

- **Published:** LRS 1977, Blokhuis 1984, Delsarte–Goethals–Seidel 1977, Musin 2009 and Glazyrin–Yu 2018.
- **Preprint:** only Yi's Theorem 1.4. §4 traces its proof to the published inputs.

## 2. What Lean covers, and the exact interface to the written proof

`formal/Audit.lean` l.75–80 states `Audit.isosceles`:

```
theorem isosceles {s g M Mprev iso : ℕ} (lo : 25 ≤ 4 * s + 1) (hi : 4 * s + 1 ≤ 45)
    (extract : bound (4 * s + 1) + 2 ≤ g → ratioCases s)
    (spherical : M = bound (4 * s + 1)) (previous : Mprev = bound (4 * s))
    (yi : iso = max g (max (M + 1) (Mprev + 3))) :
    iso = bound (4 * s + 1) + 1
```

Here `bound d = (d+1).choose 2 = B_d` (`Transfer.lean` l.326). The four hypotheses are exactly the written inputs, and this guide covers each one.

| Lean hypothesis | Meaning | Where it is proved |
|---|---|---|
| `yi` (l.78) | Yi's Theorem 1.4 in dimension d | §4 |
| `spherical`, `previous` (l.77) | M(d) = B_d, M(d−1) = C(d,2) | Musin, Glazyrin–Yu (§4.3) |
| `extract` (l.76) | A two-distance set with B_d+2 points yields `ratioCases s` (`Transfer.lean` l.440–444): some k ≥ 2 such that k ≥ 4 gives `relative d k N`, and (k−1)k ≡ 2 (mod 4) gives an `Encoding` | LRS for k; §3 for `relative`; §5 for `Encoding` |

The predicate `relative` (`Transfer.lean` l.403–404) reads

```
def relative (d k N : ℕ) : Prop :=
  N * (4 * k * (k - 1) - d) ≤ 4 * k * (k - 1) * (d + 1)
```

The structure `Encoding n m l` (`Transfer.lean` l.286–294) has five fields: a `Singular` subspace `D`, a map `T`, and the conditions `sound`, `onto` and `cosets`. §5.2 matches each field to the paper.

Everything downstream of these hypotheses is proved in Lean. This covers cancellation, fibre sizes, both Gauss sums, the opposite signs, the rank saturation, the exclusion of k ≥ 4 and the six numbers. EPAD audited the CI at this commit. We read the statements and did not rebuild them.

## 3. The ratio bound, proved in full (EPAD item: Bu et al., Proposition 4.1)

**Lemma R.** Let X ⊂ ℝ^d have N points, and let all squared distances between distinct points lie in {α, β}, with 0 < α < β. Put γ = (α+β)/(β−α). Then

  γ²(N−1−d) ≤ (d+1)(N−1).

**Proof.**

1. **The matrix.** Let D = (|x_i−x_j|²) be the squared-distance matrix, J the all-ones matrix, and B = γJ − (2/(β−α))D.
   - The diagonal of B is γ.
   - An off-diagonal entry is γ − 2α/(β−α) = 1 or γ − 2β/(β−α) = −1.
   - Hence tr B = Nγ and tr B² = Nγ² + N(N−1).
2. **A null subspace.**
   - Let G = (⟨x_i, x_j⟩) be the Gram matrix and q = (|x_i|²). Then D = q1ᵀ + 1qᵀ − 2G.
   - Put V = ker G ∩ 1^⊥. Since rank G ≤ d, dim V ≥ N−d−1.
   - For z ∈ V we have zᵀJz = (1ᵀz)² = 0 and zᵀDz = 2(qᵀz)(1ᵀz) − 2zᵀGz = 0. So zᵀBz = 0.
3. **At most d+1 positive eigenvalues.**
   - Let P be the span of the eigenvectors of B with positive eigenvalues. Then zᵀBz > 0 for every nonzero z ∈ P.
   - If dim P ≥ d+2, then dim P + dim V > N, so P ∩ V contains some z ≠ 0. That contradicts step 2.
4. **Conclusion.**
   - Let λ_1, …, λ_p be the positive eigenvalues, with p ≤ d+1. Since α, β > 0, we have γ > 0.
   - Then 0 < Nγ = tr B ≤ Σλ_i, so N²γ² ≤ (Σλ_i)² ≤ p·Σλ_i² ≤ (d+1)·tr B² = (d+1)N(γ² + N − 1).
   - Dividing by N and rearranging gives γ²(N−1−d) ≤ (d+1)(N−1). ∎

**Remarks.**
- This is the proof of Bu et al., Proposition 4.1. They assume γ² > d+1 only to divide and state the bound as N ≤ (d+1)(γ²−1)/(γ²−d−1). In the multiplied-out form above no hypothesis is needed.
- Yi, Lemma 8.4 (src l.533–554), states exactly this inequality, "in a form that does not require γ² > n+1", and gives a second proof.
  - Yi's proof applies (tr G)² ≤ n·tr G² to the centred Gram matrix G = −½PDP. It then uses Cauchy–Schwarz on ‖A1‖² and minimises over σ = 1ᵀA1/N.
  - We checked both proofs line by line. A symbolic check confirms that the two final forms are identical (§6).
- **Equivalence with Lean.** With γ = 2k−1 we have γ² = A+1, where A = 4k(k−1). Then
  (A+1)(N−1−d) ≤ (d+1)(N−1) ⟺ A(N−1−d) ≤ dN ⟺ N(A−d) ≤ A(d+1).
  This is `relative d k N`. Lean uses it only for k ≥ 4, where A ≥ 48 > 45 ≥ d, so the natural-number subtraction is harmless.

**Application (paper l.240–253).**
- Retain N = B_d+2 points.
  - They are not equidistant, because N > d+1.
  - N > 2d+3, because d² − 3d − 2 > 0. So LRS gives the squared distances 2(k−1), 2k with an integer k ≥ 2, and then γ = 2k−1.
- Lemma R gives (2k−1)² ≤ (d+1)(N−1)/(N−1−d). With N−1 = (d²+d+2)/2 and N−1−d = (d²−d+2)/2, this is
  (d+1)(d²+d+2)/(d²−d+2) = d+3 + (4d−4)/(d²−d+2).
- The last fraction is < 1, since (d−2)(d−3) > 0. The exact values are:

| d | N = B_d+2 | (d+1)(N−1)/(N−1−d) | allowed k |
|---|---:|---|---|
| 25 | 327 | 8476/301 ≈ 28.16 | 2, 3 |
| 29 | 437 | 13080/407 ≈ 32.14 | 2, 3 |
| 33 | 563 | 19108/529 ≈ 36.12 | 2, 3 |
| 37 | 705 | 26752/667 ≈ 40.11 | 2, 3 |
| 41 | 863 | 36204/821 ≈ 44.10 | 2, 3 |
| 45 | 1037 | 47656/991 ≈ 48.09 | 2, 3 |

- So (2k−1)² < 49, and k ∈ {2, 3}. Then k(k−1) ∈ {2, 6} is ≡ 2 (mod 4), and Theorem 1 applies with a = k−1 and b = k.
- The method stops at d = 49. That is the first d ≡ 1 (mod 4) where the bound is ≥ 49, namely 61300/1177 ≈ 52.08, so k = 4 is no longer excluded.

## 4. Yi's Corollary 1.5 in dimensions 25–45 (EPAD item: Yi, Corollary 1.5)

### 4.1 The statements used

- **Yi, Theorem 1.4 (src l.121).** For every d ≥ 2, iso(d) = max{g(d), M(d)+1, M(d−1)+3}. Here M(a) is the largest size of a spherical two-distance set in ℝ^a.
- **Yi, Corollary 1.5 (src l.130).** Let d ≥ 8, and suppose neither d nor d−1 is of the form (2k+1)²−3. Then iso(d) = max{g(d), B_d+1}.
  - The proof (src l.737–739) uses only Theorem 1.4 and Glazyrin–Yu: M(d) = B_d and M(d−1) = C(d,2), so M(d−1)+3 ≤ M(d)+1.
- Theorem 1.4 follows from two results (src l.720–722):
  - Theorem 1.6 (src l.143): iso(d) = max{g(d), M(d)+1, M(d−1)+3, pyr(d)+1}.
  - Theorem 1.7 (src l.152): pyr(d) ≤ B_d.
- **Yi's statement of independence (src l.160).** The proof of Theorem 1.4 in Sections 7–9 uses, from the earlier sections, only Section 2. "In particular it does not depend on" the values of g, which are where Bu et al. enter Yi's introduction.

### 4.2 The proof path, item by item

| Yi item (src lines) | Content | What we checked | Inputs |
|---|---|---|---|
| Lemma 2.1 (166–179) | Gallai-type lemma: a colouring of K_n without rainbow triangles that uses ≥ 3 colours has a disconnected colour class | The induction, steps (i)–(iii), and the final count of colours at v | none |
| Lemma 2.2 (181–186) | Blokhuis split S = X ⊔ Y, with each y equidistant from X | Direct from Lemma 2.1 | none |
| Lemma 2.3 (188–193) | ⟨y−y′, x−x′⟩ = 0; dimension inequality; ‖y−x‖² = ‖y−c_X‖² + ρ_X² | Direct computation | none |
| Prop. 2.4, 2.5 (197–214) | Complete decompositions exist; \|S_i\| ≤ M(a_i) for i < k and \|S_k\| ≤ g(a_k) | The minimal-X argument; sphere ∩ aff S_i is a sphere of positive radius | none |
| Remark 2.7 (220–226) | Lower bound iso(d) ≥ max{g(d), M(d)+1, M(d−1)+3} | Each triangle type | none |
| Lemma 2.8 (230–248) | The set C, and its properties (i)–(iii) | Each case of (eq:iso) | none |
| (eq:general) (380–382) | g(a) ≤ C(a+2,2) and C(a+1,2) ≤ M(a) ≤ a(a+3)/2 | Statement only | Blokhuis 1984, DGS 1977 |
| Lemmas 7.1–7.3 (398–427) | v(a) = C(\|a\|+2,2) − e₂(a); non-special ⇒ v(a) ≤ B_d for d ≥ 5; special types are ≤ L(d) | By hand, and exhaustively over 540,623 compositions for 5 ≤ d ≤ 45 (§6) | (eq:general) |
| Lemma 7.4 (431–446) | The type (1, d−1) gives one of cases (a)–(d) | Each case. In case (c), c ≠ m because three collinear points cannot lie on a sphere | Lemma 2.8 |
| Lemma 7.5 and proof of Theorem 1.6 (448–459) | Mirror image of the apex; only case (d), a pyramid, escapes the count | Each case | the above |
| Lemmas 8.1, 8.2 (481–510) | The identity for Σu(x)v(y)⟨x,y⟩² on A^⊥; a set attaining Blokhuis' bound is unisolvent for 𝒫₂ | Term by term | none |
| Lemma 8.4 (533–554) | The ratio bound (§3 above) | Line by line; sympy | none |
| Theorem 8.7 (604–651) | Two concentric spheres ⇒ (i) 4r₁r₂ = n(λ−a)(b−λ); (ii) spherical 2-designs; (iii) \|T_i\|φ(r_i) = ab | Steps 1–3: the basis h_y (needs 2λ ≠ a+b and r₂ > 0), the Laplacian, the functional Λ. Also tested on Lisoněk's 45-point set (§6) | Lemma 8.2, (eq:general) |
| Lemma 9.1 (667–676) | Musin: α+β ≥ 0 ⇒ \|S\| ≤ C(n+1,2) | The x ↦ −x trick and ‖u‖² ≤ 0 | proof included by Yi |
| Proof of Theorem 1.7 (678–718) | Cases 1–3, then the pyramid | Case 1 by Lemma 9.1. Case 2: \|T₁\| ≤ γ−1 forces γ ≥ n+2, against γ² ≤ n+3 from Lemma 8.4. Case 3: the identities for U and V and N = (n+2)/2, symbolically (§6) | Lemmas 8.4, 9.1, Theorem 8.7 |
| Proof of Theorem 1.4 (720–722) | Theorem 1.6 + Theorem 1.7 + (eq:Lbig) | Direct | the above |
| Proof of Corollary 1.5 (737–739) | Theorem 1.4 with M(d) = B_d and M(d−1) = C(d,2) | Direct | Glazyrin–Yu |

**Not on the path, and not used:**
- Yi §§3–6. From §3, only the published statements of Musin and DGS reappear, through (eq:general) and Corollary 1.5.
- Lemma 8.3, Proposition 8.5 and Corollary 8.6. Lemma 8.3 serves only Proposition 8.5.
- Sections 10–11.

Bu et al. enter Yi's arguments in only three places, and none of them is on the path:
- the values of g in Yi's introduction;
- Theorems 3.1–3.2, which are used in §§4–6;
- the proof of Proposition 8.5 (src l.581).

Yi attributes Lemma 8.4 to Bu et al. (src l.531), but proves it in full.

### 4.3 The published inputs

- **Larman, Rogers and Seidel (1977).** A two-distance set in ℝ^d with more than 2d+3 points has squared distance ratio (k−1)/k for an integer k ≥ 2.
- **Blokhuis (1984).** g(a) ≤ C(a+2,2).
- **Delsarte, Goethals and Seidel (1977).** M(a) ≤ a(a+3)/2.
- **M(a) = C(a+1,2) for 24 ≤ a ≤ 45.**
  - Musin (2009) covers 23 < a < 40.
  - Glazyrin and Yu (2018) prove M(a) = C(a+1,2) for all a ≥ 7 outside {(2k+1)²−3 : k ≥ 2} = {22, 46, 78, …}.
  - That exception set misses [24, 45]. So for each of the six d, both d and d−1 lie in [24, 45], as paper l.255–256 says ("strictly between 22 and 46").
- **The Lean link.** These inputs are exactly the hypotheses `spherical` and `previous`. Theorem 1.4 is `yi`. So Lean reproduces Corollary 1.5 from Theorem 1.4 and Glazyrin–Yu, rather than assuming the corollary.

## 5. From points to binary data: paper l.94–235 (EPAD item: "the passage from points to the binary data")

### 5.1 Step by step

| Lines | Claim | Why it holds |
|---|---|---|
| 94–96 | N = B_d+2 = (2m+1)(m+1)+2 is odd | m even ⇒ m+1 odd ⇒ (2m+1)(m+1) odd |
| 100–104 | After translating one point to 0, all inner products are integers; the integer span Λ of the points is an even lattice of rank r ≤ d | ⟨x_i,x_j⟩ = (\|x_i\|² + \|x_j\|² − \|x_i−x_j\|²)/2, with all three terms in {0, 2a, 2b}. The norms are even. Λ ⊆ L₀^\*, the dual (in the real span) of the lattice L₀ spanned by a maximal independent subset of the points, so Λ is discrete |
| 104–111 | G is the Gram matrix of a basis of Λ, integral and symmetric with even diagonal; q_i = ½z_iᵀGz_i; K is the module of integral affine relations; W = K mod 2 | Definitions |
| 112–114 | The (1, z_i) generate ℤ^{r+1}; K is a direct summand; dim W = N−r−1 | The z_i generate ℤ^r, because Λ is the integer span of the points (G3). One z_i is 0, so (1,0) is a column. So c ↦ Σc_i(1,z_i) maps ℤ^N onto ℤ^{r+1}, and its kernel K has free cokernel. Hence K ⊗ 𝔽₂ embeds in 𝔽₂^N with dimension N−r−1 |
| 115–118 | C = Σc_i z_i z_iᵀ has even diagonal; h = Σc_i q_i = ½tr(CG) | C_kk = Σc_i z_ik² ≡ Σc_i z_ik = 0 (mod 2) |
| 119–125 | (integral): ab·Σc_i² = tr(CGCG) + 2h² | u_ij = ½\|x_i−x_j\|² ∈ {a, b} for i ≠ j, and u_ii = 0, so (u_ij−a)(u_ij−b) = abδ_ij. Multiply by c_ic_j and sum. Σc_i = 0 and Σc_iz_i = 0 kill Σc_ic_j, Σc_ic_ju_ij, the q_i²-terms and the mixed terms. What remains is 2h² + Σc_ic_j(z_iᵀGz_j)² = 2h² + tr(CGCG). This is the same computation as Yi, Lemma 8.1 |
| 127–149 | Lemma 1: F(C,G) = tr(CGCG)/4 + tr(CG)²/8 is an integer, and its parity depends only on C, G mod 2 | F is quadratic in C. On the basis 2E_ii and S_ij it takes the values 3G_ii²/2 (even, since G_ii is even) and G_ij² + G_iiG_jj/2 ≡ G_ij. The bilinear part is ½tr(AGBG) + ¼tr(AG)tr(BG). It is even when A = 2E_ii, because B and G have even diagonals. For S_ij, S_kl it equals (polar), also when the pairs share an index. So C_ii/2 never affects the parity |
| 154–157 | q(w) = wt(w)/2 mod 2 on the even words E; its polar form is the dot product; the form is nonsingular on E | wt(w+w′) = wt w + wt w′ − 2\|w∩w′\|. The radical of the dot product on E is E ∩ ⟨1⟩ = 0, since N is odd |
| 159–163 | G mod 2 is alternating of even rank t ≤ d−1; a symplectic basis lifts to an integral one | Even diagonal ⇒ alternating ⇒ even rank. t ≤ r ≤ d, and d is odd (G3). SL_r(ℤ) → GL_r(𝔽₂) is onto, since elementary matrices lift |
| 164–170 | T: W → Alt_t, c̄ ↦ (C mod 2) restricted to [t]×[t], is linear; the parity of F(C,G) is a quadratic form Q(T c̄) | C mod 2 depends only on c mod 2 and has zero diagonal. Every term of the parity formula from Lemma 1 involving an index outside [t] contains a factor G_ij ≡ 0 |
| 170–177 | (transfer): Q(T c̄) = q(c̄) | Dividing (integral) by 4 gives F = (ab/2)(Σc_i²/2), with ab/2 odd and Σc_i² even. And Σc_i² ≡ wt(c̄) (mod 4), since odd squares are ≡ 1 (mod 8) and even squares are ≡ 0 (mod 4) |
| 180–181 | D = ker T ⊆ W^⊥, the orthogonal complement in E | For x ∈ D and y ∈ W, polarising (transfer) gives x·y = q(x+y) − q(x) − q(y) = Q(Tx + Ty) − Q(Tx) − Q(Ty) = Q(Ty) − Q(0) − Q(Ty) = 0 (G3) |
| 183–189 | C(d−1,2) = N−1−2d ≤ N−1−2r ≤ dim W − dim D = rank T ≤ C(t,2) ≤ C(d−1,2); hence r = d, t = d−1 = 2m, T is onto, and D = W^⊥ has dimension d; q vanishes on D | N−1−2d = (d−1)(d−2)/2. dim D ≤ dim W^⊥ = (N−1) − (N−r−1) = r, by nonsingularity. All inequalities become equalities. q(x) = Q(0) = 0 for x ∈ D. The arithmetic is Lean `Audit.ranks` |
| 192–204 | (gauss): Re((1+i)^N) = Σ_E(−1)^q = Σ_W(−1)^q = 2^d Σ_{Alt_{2m}}(−1)^Q | First: the even part of the binomial expansion. Second: for v ∈ D, q(w+v) = q(w) + w·v. Averaging over v kills every w ∉ D^⊥, and D^⊥ = W by nonsingularity. Third: (transfer), with T onto and fibres equal to cosets of D, of size 2^d (G3). In Lean: `cancel_outside`, `reduce`, `fibre`, `transfer` |
| 207–219 | (split): Q(A) = Σx_j + Σ_{j<k}x_jx_k + Σ_{j<k}(u_jk z_jk + v_jk w_jk) | Diagonal values: G_ij = 1 only inside a pair. Two internal entries couple through G_ijG_kl. A cross entry (p, q) couples, through G_ikG_jl or G_ilG_jk, only with (p′, q′), where ′ is the partner. It couples with no internal entry. We tested this against the definition for t = 2, 4, 6 (§6) |
| 220–230 | Σ_{Alt_{2m}}(−1)^Q = 4^{C(m,2)}·Re((1+i)^{m+1}) | Each of the C(m,2) blocks gives (Σ_{u,z}(−1)^{uz})² = 4. The internal part has sign (−1)^{ℓ(ℓ+1)/2} on weight ℓ, with period +, −, −, +, which is Re((1+i)i^ℓ). In Lean: `planes`, `blocks`, `internal`, `odd_sum` |
| 232–235 | Opposite signs | N = 2m² + 3(m+1) ≡ 3(m+1) (mod 8), as m is even. With j = m+1 odd, cos(3jπ/4) = −cos(jπ/4) ≠ 0, and both sides of (gauss) carry positive powers of 2. In Lean: `opposite`, `obstruction` |

### 5.2 The Lean `Encoding` is what §5.1 constructs

For the k = 2, 3 branch, `extract` must supply `Encoding (bound d + 2) (2s) (2 * (2s).choose 2)`, where d = 4s+1. In this structure n = N, m = 2s = (d−1)/2, and l = m(m−1) is the number of hyperbolic planes (paper l.275).

| Field | Paper |
|---|---|
| `D : Singular n`: a nonempty set of words closed under addition, all of weight ≡ 0 (mod 4) | D = ker T, a subspace (l.181). q vanishes on D (l.189), so weights are ≡ 0 (mod 4) |
| `D.orth`: the words of even weight orthogonal to D | D^⊥ = W, because D = W^⊥ (l.188) and E is nonsingular (l.157) |
| `T : Cube n → Code m l` | T of l.166, written in the symplectic coordinates of l.208–210: x_j internal, (u,z) and (v,w) for each block |
| `sound`: `ambient x = codeSign (T x)` on `D.orth` | `ambient x` = (−1)^{wt/2} = (−1)^{q(x)}. `codeSign` = (−1)^{ℓ(ℓ+1)/2}·∏(−1)^{uz} = (−1)^{Q}, by (split). Equal by (transfer) |
| `onto` | T is surjective (l.188) |
| `cosets`: `T x = T y ↔ x + y ∈ D` | T is linear and D = ker T |

So the only written step between an actual point set and the Lean theorem is §5.1, and we found no gap in it.

## 6. Independent checks run on 25 December 2026

Our own scripts (`theorem_checks.py`, `corollary_checks.py`) are not part of this repository. They use exact integer, rational or symbolic arithmetic, run in seconds, and we reran them on 25 December with identical output. We ran no code from the repository.

**Theorem 1 and §5:**
- **Lemma 1.** Integrality and parity on 4,000 random pairs (C, G) of integral symmetric matrices with even diagonal, of orders 1–6: 0 failures.
- **(split).** Checked against the definition of Q on every A ∈ Alt_t, for t = 2, 4, 6 (2, 64 and 32,768 matrices): 0 mismatches. The Gauss sums 0, −8 and −256 match 4^{C(m,2)}·Re((1+i)^{m+1}).
- **Opposite nonzero signs** in (gauss) for every d ≡ 1 (mod 4) with 5 ≤ d ≤ 401: 0 failures.
- **N−1−2d = C(d−1,2)** for 2 ≤ d < 500.
- **(integral) and (transfer) on actual point sets,** each with 3,000 random integral affine relations: 0 failures for both identities.
  - J(6,2): N = 15, squared distances {2, 4}, ab = 2.
  - The Steiner triple system on 9 points inside J(9,3): N = 12, squared distances {4, 6}, ab = 6.

**§3 and §4:**
- **(A)** The ratio table of §3: exact fractions, N > 2d+3, and d, d−1 not of the form (2j+1)²−3.
- **(B)** Bu et al.'s form minus Yi's form of the ratio bound: 0. Yi's minimum over σ: confirmed.
- **(C)** Yi Lemma 7.2 over all 540,623 compositions with \|a\| = d, 5 ≤ d ≤ 45: 0 failures. Lemma 7.1 on 20,000 random compositions: 0 failures.
- **(D)** The proof of Theorem 1.7, symbolically.
  - Case 2: the radii, the inner products, and |T₁| ≤ γ−1.
  - Case 3: (i) ⟺ (eq:tquad); the three identities (eq:UV) modulo (eq:tquad); and N = n/2 + 1.
- **(E)** Lisoněk's 45-point set in ℝ⁸ (squared distances 2 and 4).
  - Lemma 8.2: the 𝒫₂ evaluation matrix has rank 45.
  - Theorem 8.7 (i): 448/81 = 448/81.
  - Theorem 8.7 (ii): both shells are 2-designs.
  - Theorem 8.7 (iii): 8 = 8 = ab.
  - r₁ − r₂ = 2/3 ≠ b − a, consistent with Theorem 1.7.
- **(F)** J(d+1,2) together with its centroid is isosceles for 5 ≤ d ≤ 12.

## 7. Suggested wording changes (none affects correctness)

- **G1 (recommended): inline the ratio bound.** Replace l.245–246, "The relative bound of Bu et al. [Prop 4.1], in the form of [Yi, Lemma 8.4]", with Lemma R of §3, statement and proof. It takes about eight lines. Then cite Bu et al. and Yi only for credit. This removes one preprint from the dependency list.
- **G2: name the exact input from Yi.** After l.257 add: "We use from [Yi] only Theorem 1.4, proved in Sections 2, 7, 8 (Lemmas 8.1, 8.2, 8.4, Theorem 8.7) and 9. These do not use [Bu] or the values of g. The remaining inputs are Blokhuis' bound, the absolute bound of Delsarte, Goethals and Seidel, and M(a) = C(a+1,2) for 24 ≤ a ≤ 45 (Musin; Glazyrin and Yu)." At l.256 change "Yi's Corollary 1.5 gives" to "Yi's Theorem 1.4 with Glazyrin and Yu (his Corollary 1.5) gives", to match the Lean hypothesis `yi`.
- **G3: one-clause justifications.**
  - l.112: add "and the z_i generate ℤ^r".
  - l.159: "t ≤ d−1 since t is even and d is odd".
  - l.181: spell out "for x ∈ D and y ∈ W, q(x+y) − q(x) − q(y) = x·y and Q(T(x+y)) = Q(Ty)".
  - l.194: "since T is surjective by the rank count".
  - l.243–248: "so γ = 2k−1".
- **G4: credit.** The README and l.266–268 list Bu et al. as an input. After G1 it is only a credit.

Applying G1–G4 changes `paper.tex` and requires rebuilding `paper.pdf`. This guide does not make those changes.

## 8. Reviewer route (about one hour)

1. Theorem 1 was already checked by EPAD. §5.1 can be used to tick the extraction (l.98–189) row by row. Then match §5.2 against `Transfer.lean` l.286–294 (5 min).
2. Ratio bound: read Lemma R in §3, which has four steps. Optionally compare it with Yi src l.541–549 or Bu et al., Proposition 4.1. Then check the table, or the identity d+3 + (4d−4)/(d²−d+2) and (d−2)(d−3) > 0 (10 min).
3. Yi's Theorem 1.4 (about 40 min):
   - src l.720–722: Theorem 1.4 = Theorem 1.6 + Theorem 1.7.
   - src l.455–459, then Lemmas 7.1–7.4 (src l.398–446): Theorem 1.6.
   - src l.678–718: Theorem 1.7, using Lemma 8.2 (5 lines), Theorem 8.7 (src l.616–651) and Lemma 9.1.
   - src l.737–739: Corollary 1.5.
   - The most delicate points are Step 1 of Theorem 8.7, where the h_y form a basis of Z (this needs 2λ ≠ a+b and r₂ > 0), and Case 3 of Theorem 1.7, whose algebra is mechanical.
4. Confirm that the GY exception set {22, 46, …} misses [24, 45] (1 min).

## 9. Honest limits

- We did not rebuild the Lean project or run the CI, `checks/gauss.py` or `formal/verify.py`. We read the Lean statements quoted above. EPAD audited the CI run at this commit.
- We did not re-check the proofs of the published inputs: LRS, Blokhuis, DGS, Musin and Glazyrin–Yu. Musin's lemma (Yi's Lemma 9.1) we did check, since Yi includes its proof.
- We did not read Yi §§3–6 and §10, or Bu et al. outside Proposition 4.1. None of them is on the path.
- From Lee and Yu we used only the statement of their Theorem 1.2, for context.
- We read `paper.tex`, not `paper.pdf`. The PDF's hash matches `SHA256SUMS`, and `checks/build.sh` compares it in CI.
- We did not search the literature again after 23 December.

---

Prepared on 25 December 2026 with assistance from Anthropic's Claude.
