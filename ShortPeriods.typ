#set document(title: "Short periods in the ternary square digit-shift problem", author: "Liuning Peng", date: datetime(year: 2026, month: 12, day: 22))
#set page(paper: "a4", margin: (x: 24mm,y: 24mm), header: context [#set text(size: 8.5pt,fill: rgb("34556b")); LIUNING PENG #h(1fr) NUMBER THEORY  /  PREPRINT #h(8pt) #counter(page).display()],footer: [#line(length: 100%,stroke: 0.4pt+rgb("bdcbd3"))#text(size:8.5pt,fill:rgb("34556b"))[A402459   /   Ternary squares #h(1fr) 22 December 2026   ·   v2]])
#set text(size:11.7pt, lang:"en")
#set par(justify:true,leading:0.76em,spacing:0.92em)
#show heading: set text(fill:rgb("163c54"))
#show link: set text(fill: rgb("046956"))
#show raw: set text(size: 9.3pt)
#let ord = math.op("ord")
#let tag(t) = text(weight:"bold",fill:rgb("075f59"),t)
#let card(body) = block(width:100%,inset:11pt,fill:rgb("eff5f5"),stroke:(left:2pt+rgb("14726e")),body)
#text(23pt,weight:"bold",fill:rgb("163c54"))[Short periods in the ternary square #linebreak() digit-shift problem]
#v(4pt)
*Liuning Peng* #h(9pt) Independent Researcher
#v(6pt)
#tag[Abstract.] Suppose that a positive square written in base three has only digits zero and one, and that increasing every digit by one gives another square. We prove a restriction on the two factors of the difference of the reduced squares. For each fixed nonnegative integer $s$, once the word length $L$ exceeds an explicit threshold, the condition $gcd(x,y)<=L^s$ forces three to have multiplicative order $L$ modulo each factor. The main case is a return after half the word. A rational approximation at that scale has a small denominator but retains the full period. An orbit bound rules out this combination. We give a uniform bound for period quotients over all divisors of a denominator. We distinguish its Lean 4 proof and explicit threshold from the qualitative consequence of an earlier digit estimate. These results leave the unrestricted ternary question unsettled.

= 1. From digit shifts to two orders

Write $X=x^2=sum_(i=0)^(L-1) w_i 3^i$, with $w_i in {0,1}$ and $w_(L-1)=1$. The base-three question associated with OEIS A402459 [1] asks whether the shifted number can also be a square. This requires
$ y^2-X=R_L, quad R_L=(3^L-1)/2. $
Following the reduced-root approach [9], take positive roots, put $g=gcd(x,y)$, $u=x/g$, $v=y/g$, and write $q=v^2-u^2$. For a modulus $m$ coprime to three write $o(m)=ord_m(3)$, with $o(1)=1$.

#card[*Theorem 1 (two full orders).* For every integer $s>=0$ there is an effectively specified $L_0(s)$ such that any such pair with $L>=L_0(s)$ and $g<=L^s$ satisfies
$ o(v-u)=o(v+u)=L. $]

Equivalently, along any sequence of solutions of unbounded increasing length with at least one shorter order, $g/L^a$ tends to infinity for each fixed integer $a>=0$. Indeed, apply the theorem with $s=a+1$. The threshold depends on $s$. This assertion supplies no numerical exclusion at a particular small length.

The distinction between the period of a product and those of its factors matters here. For example, three has order four modulo five and order three modulo thirteen. Modulo their product the order is twelve. Our result shows that a comparable loss of period on either side is incompatible with the digit constraint in the stated range.

The proof uses two independently checkable Lean files. Sections 2 and 3 give the arithmetic argument. Section 4 states the formal orbit estimate and describes its proof. Section 5 concludes the proof. Sections 6–9 compare earlier work, isolate the contribution of the formalization and examine two alternative formulations.
#pagebreak()
= 2. Repetitions and the primitive period

Write $S_n(t)=1+t+dots.c+t^(n-1)$. We first recall the arithmetic behind the repeated-block reduction of YizhiJiao [2]. A same-problem account [8] already excludes every repetition count. Its companion files include a formal Jacobi obstruction. We include the argument to identify the hypotheses used in Section 3. The classical inputs are the odd-index result of Rotkiewicz [3, Theorem 5′] and the square case of the Nagell–Ljunggren equation [4, Theorem NL(i)].

#tag[Lemma 2.] For $h>=1$ and any odd prime $p$, the equality $S_p(3^h)=p z^2$ is impossible for an integer $z$.

*Proof.* Write $h=2^a b$ with $b$ odd and put $T=3^b$. For the base $T$, the odd-index obstruction follows from [3] with roots $T,1$ and parameters $T+1,T$. Here $T equiv -1 mod 4$. For clarity, the Jacobi argument is as follows. For coprime positive odd $m,n$, the Jacobi symbol of $S_m(T)$ modulo $S_n(T)$ equals one. Indeed each odd-index sum is one modulo twelve, so reciprocity permits exchanging indices. Reducing the larger index modulo the smaller gives a remainder $r$. If $r$ is even and nonzero, replace it by $n-r$ using
$ S_r(T) equiv -T^r S_(n-r)(T) mod S_n(T). $
The multiplier has symbol one. Induction ends at index one. If $S_p(T)=p z^2$, Fermat's theorem gives $T equiv 1 mod p$. Choose an odd positive representative $m$ of a quadratic nonresidue modulo $p$. Then $S_m(T) equiv m mod p$ and reciprocity gives symbol $-1$ for $p$ modulo $S_m(T)$, contradicting the symbol just obtained for $S_p(T)$.

For even lengths iterate the factorization
$ S_p(3^h)=S_p(T) product_(j=0)^(a-1) S_p(-T^(2^j)). $
The leading factor is coprime to the remaining product. A common prime would be odd and satisfy $T^p equiv 1$ modulo that prime. Multiplying the corresponding negative-base sum by $1+T^(2^j)$ would then give both zero and two modulo the prime. Hence the leading factor must be a square or $p$ times a square. Only the former remains. By [4] this forces $T=3$ and $p=5$, impossible since $5z^2$ cannot be one modulo three. #h(1fr) $square$

#tag[Corollary 3.] No solution is a repetition. Group the word into $p$ equal blocks of length $h$ for a prime divisor $p$ of the repetition count. If their unshifted and shifted values are $A,B$, then $A Q,B Q$ are squares with $Q=S_p(3^h)$. The squarefree part of $Q$ divides $A,B$, hence $R_h$. Since $Q equiv p mod R_h$, it is one or $p$. Lemma 2 and reduction modulo three for $p=2$ exclude the latter. If $Q$ is square, [4] leaves $(h,p)=(1,5)$ for odd $p$. For $p=2$, factoring $Q-1=3^h$ gives $h=1$. In both cases $B=2$, impossible.
#pagebreak()
= 3. The half-length obstruction

The fraction $X/R_L=u^2/q$ is reduced on the right. Its purely periodic ternary expansion repeats the block of digits $2w_i$, read from high to low. The all-ones word is impossible since then $y^2=2x^2$. By Corollary 3 the least period is $L$, so $o(q)=L$. The size of the leading digit and $X<R_L$ give
$ 2q<3u^2, quad u^2<q, quad 3^L=1+2q g^2. $
Every rotation of the doubled block starts with zero or two. In particular, for $r_i=(3^i u^2) mod q$, either $3r_i<q$ or $3r_i>=2q$. These conditions together with positivity and $gcd(u,v)=1$ are called #raw("CoverHit") in the formal proof.

Take $d$ to be either of $v-u,v+u$ and $e$ the other, so $q=d e$. We have $e<6d$ in either orientation, since $v/u>sqrt(2)$ and $(sqrt(2)+1)^2<6$. The order $k=o(d)$ divides $L$. If $3k<=L$, then $d<=3^k-1$ and $3^L=1+2g^2 d e$ imply $3^(L-2k)<=12g^2$. This is impossible for $g<=L^s$ and $L>=(64s+6)^2$ by #raw("rso_growth"). The only proper divisor left is $k=L/2$.

*The central fractions [10].* Let $L=2h$, $T=3^h$, $S=T^2-1$ and $m=(T-1)/d$. Use $V=T x-y$ when $d=v-u$, and $V=T x+y$ when $d=v+u$. Reduce $V/S=A/F$. Two properties drive the argument.
$ F < 16g^2, quad o(F)=L. $
Indeed, $m^2<2g^2 e/d<12g^2$. Also $m(T+1)=2g^2 e$. The two choices of sign give $2V=plus.minus g d (m e-(T+1))$. Since $S=2g^2 d e=d m(T+1)$, multiplying this identity by $2g m$ gives $4g m V/S=plus.minus (m^2-2g^2)$. Thus $F$ divides $4g m$ and $F<16g^2$. This arithmetic alone gives no lower bound for the order.

*Why the order survives.* For $r=o(F)$ we have $r divides 2h$ and $S divides (3^r-1)V$. The proof in #raw("signed_root_period") excludes $r divides h$ by #raw("signed_half_gap"). Hence $2h/r$ is odd. Quotient three is excluded by #raw("cubic_no_return"). For quotient at least five, $r$ is even and $2r+1<=h$, precisely the range excluded by #raw("end_no_return"). Both exclusions use the digit constraint.

#tag[Transfer.] For either central fraction the formal lemma #raw("rsh_candidate") proves the full order and $abs(A^2 T^2/F^2-X)<=4T$. Consequently, if $L>=512$ and $F^2<=2^floor(L/8)$, the first $2 floor(L/8)$ residues $A^2 3^i mod F^2$ lie in the lower half of the residue interval (#raw("rsk_transfer")). Indeed, the digits of $X$ put $3^i X/T^2$ in the lower half modulo one. The approximation error is at most $4 dot 3^i/T$, smaller than the distance from a grid point of denominator $F^2$ outside this half to its endpoints. Section 4 bounds such a period in terms of $F$.

#pagebreak()
= 4. A bound for restricted orbits

#tag[Formal lemma 4.] Let $F,M,L>0$, with $F$ coprime to three, $o(F)=L$, $F divides M$ and $M divides F^2$. Suppose $gcd(c,M)=1$. Put $n=floor(L/8)$. Require the following implication:
$ L>=512 " and " M<=2^n quad ==> quad 2(c 3^i mod M)<=M quad (0<=i<2n). $
For each integer $C>=0$ there is an explicit $K(C)$ such that for every positive $B divides F$,
$ (L/o(B))^(C+1)<=K(C) F/B. $
In particular $L^(C+1)<=K(C) F$. This is #raw("spz_relative") and #raw("spz_absolute") under #raw("RSISource"). The paper uses the machine-checked lemma as an input. We outline the proof, with the formal source supplying the detailed analytic estimates.

*Where the estimate comes from.* Fix $L=k p^j$ with $p$ prime, $j>=1$ and $p^(j-1) divides k$. For each prime $z$ dividing $F$ but not $3^k-1$, give its exact power $Q$ in $F$ weight $floor(log_(o(z)) Q)$. The sum of these weights is #raw("RSWMass"). If it is at most $C$ while $p^j>2^245$ and $L>=(64C+6)^2$, #raw("rsi_packet") produces a modulus $p^j<=W<=L^(4C)$ and a unit $a$ with
$ n^2 <= B_0 abs(sum_(0<=i,j<n) exp(2 pi "i" a 3^(i+j)/W)), quad B_0=46221064723759104. $
Every divisor $D$ of $W$ whose prime factors have orders at most $H>=1$ has at most $C$ distinct prime factors and satisfies $D<=H^(4C)$. This controls factors with small orders.

For sufficiently large $W$, #raw("spb_reduce") and #raw("spj_packet") extract a modulus $m>1$, a step $d$, a unit $t$ and a length $R$ with $m<=R^(4b)$, where $b$ is #raw("SPSpan") at $C$. The order of $3^d$ modulo each prime divisor of $m$ is at least $R$. The sum of $exp(2 pi "i" t (3^d)^i/m)$ over $0<=i<R$ then has magnitude at least $R/(2B_0)$. But #raw("spa_cancel") gives a strict upper bound of the same size once $R$ reaches its stated threshold. It uses growth of sets of frequencies having large sums. The prime-by-prime condition matters here. For context see [5, 11]. Section 7 derives the qualitative cancellation used at this step from [11].

Thus #raw("spt_threshold") bounds $p^j$ in the low-weight case. With $U=max(2^245,(64C+6)^2,T(C))$, where $T(C)$ is the integer #raw("SPTCeiling") defined in the source, the prime-power argument in #raw("rsw_uniform") yields the stated bound with $K(C)=((U^2)!)^(C+1)$.
#pagebreak()
= 5. Conclusion and verification

*Proof of Theorem 1.* In the half-length case of Section 3 take $M=F^2$ and $c=A^2$. The transfer verifies the implication in Lemma 4, and reduction of the fraction gives coprimality. Set $C=2s$. The absolute bound gives
$ L^(2s+1) <= K(2s) F < 16 K(2s) g^2 <= 16 K(2s) L^(2s). $
This contradicts $L>=16K(2s)$. Together with the shorter-order case, this proves the theorem with $L_0(s)=max((64s+6)^2,16K(2s))$. #h(1fr) $square$

#card[*What is still missing.* Both orders can survive this test. Short orders also remain possible outside the length and common-divisor hypotheses. The theorem does not furnish an algorithm that finishes the problem by checking finitely many lengths.]

*Formal scope.* The files run separately with Lean 4.33.1 and Mathlib at #raw("0df444a"). In #raw("SpectrumOriginal.lean"), #raw("spz_short") proves a stronger digit conclusion under the arithmetic root conditions. If either order differs from $L$ in the stated range, $X$ has a ternary digit two at some $2<=i<L-1$ and all lower digits are zero or one. The equivalences #raw("exact_reduction") and #raw("spz_reduction") concern the primitive-word question. In #raw("Repeated.lean"), #raw("OMA.solution") proves the registered H2 implication [6] by a Jacobi argument and a Pell descent. Lemma 2 and Corollary 3 above are paper arguments. The source archive includes replay instructions.

*What this version contributes.* The mathematical output we emphasize is an explicit estimate for every subdenominator in Lemma 4. Its constant is independent of the divisor and the proof uses a restricted initial segment under the size condition, even for the squared modulus of Section 3. Theorem 1 needs only the absolute specialization. The two Lean files are unchanged from v1 [18]. This revision supplies attribution and comparison proofs. It reports no new solution of the primitive-word problem.

*How to check the proof.* The appendix to the source archive gives the dependency chain, the published versions compared and the distinction between formal proofs and the comparisons on the following pages. The formalization builds the needed exponential sum estimates within Mathlib. It takes no external theorem of Bourgain as an additional axiom. This distinction concerns verification and does not imply mathematical priority.
#pagebreak()
= 6. What follows from earlier work?

*The repeated word.* The archived note of steven-khimba [8], bearing a Git commit date of 30 November 2026, proves the conclusion of Corollary 3 for all lengths. The odd-length argument and the use of the square classification have substantial overlap with Section 2. Its Lean file also gives the odd-base Jacobi obstruction for bases congruent to three modulo four. The distinct deliverable here is a replayable proof of the specific registered implication [6], including the Pell descent and even-length split. We claim no priority for the repeated-word conclusion.

*An earlier route to Theorem 1.* The author's 12 December note [10] gives the following hand argument. For $L=2h$, $T=3^h$, assume
$ T^2/3 <= x^2 < T^2/2, quad y^2-x^2=(T^2-1)/2. $
For fixed positive $a, delta$, if either denominator of $(T x plus.minus y)/(T^2-1)$ is at most $L^a$, then for large enough $L$ every block of length at least $L^delta$ in $x^2$ contains a two. This statement in [10] allows illegal digits elsewhere and treats four additional gcds. We use it only to compare implications.

Suppose the shorter order is half the length. The identity in Section 3 gives $F<16g^2<=16L^(2s)<=L^(2s+1)$ for $L>=16$. Apply [10] with $a=2s+1$ and $delta=1/2$. A word all of whose digits are legal has a legal block of length $L$, a contradiction. Orders at most $L/3$ were already handled by the elementary size bound. Thus the qualitative assertion of Theorem 1 follows from [10] and elementary arithmetic. Our formal proof supplies the specific threshold without assuming that earlier note.

*The absolute estimate also has a qualitative predecessor.* The first part of [10], which uses [11] together with differencing and a polynomial argument, asserts that any fixed open arc is hit in the first $N$ powers of three times a reduced fraction of sufficiently large denominator $M$ if $M^epsilon<=N<=o(M)$ for fixed $0<epsilon<1$. Suppose $L^(C+1)>F$ in Lemma 4 along an unbounded sequence of lengths. Then $L<=F<=M<=F^2<L^(2(C+1))$. With $epsilon=1/(4(C+1))$ and $N=2 floor(L/8)$, we have $M^epsilon<=sqrt(L)<=N<=L<=o(M)$ eventually. Also $M<=2^floor(L/8)$ eventually. The open arc $(1/2,1)$ must be hit, contradicting the hypothesis. This gives the absolute estimate up to a constant. It leaves the factor $F/B$ in the relative estimate unexplained.
#pagebreak()
= 7. Complete periods, short sums and divisors

*Complete orbits.* Rahm, Solomon, Trauthwein and Weiss [12, §6.2] explain how Bourgain's subgroup theorem [13] bounds the period of a rational Cantor point of denominator $q$ by $O_epsilon(q^epsilon)$ for every $epsilon>0$. Indeed a sufficiently large subgroup relative to $q$ has cosets meeting the middle third. For $M=F$, confinement of the entire orbit to the lower half puts the doubled points in the ternary Cantor set, with a possible endpoint and a factor two in the denominator. Lemma 4 only imposes confinement for $2 floor(L/8)$ steps when its size hypotheses hold. In Section 3 the period used is $o(F)$ while the residues are computed modulo $F^2$.

*The qualitative estimate behind* #raw("spa_cancel")*.*
Fix an integer $D>=1$. Let $1<m<=R^D$, $n>=R$, with $u,t$ units modulo $m$ and $ord_p(u)>=R$ for every prime $p divides m$. Then
$ abs(sum_(i=0)^(n-1) exp(2 pi "i" t u^i/m))=o(n) quad (R -> infinity) $
uniformly in these choices. This follows from Bourgain [11, Theorem 2]. Put $H=floor(sqrt(R))$ and take each of the $k$ sets in that theorem equal to $E={u^j:0<=j<H}$. For any divisor $a>1$ of $m$ the projections of these powers modulo $a$ are distinct, by reduction modulo any prime dividing $a$. Every fiber has relative size at most $1/H<a^(-1/(4D))$ for large $R$. This verifies the projection condition with $gamma=1/(4D)$. Average the sum over shifts $j_1+dots.c+j_k$, each index in $[0,H)$. The endpoint error is at most $2k H$. Each inner average at index $i$ is bounded in modulus by $m^(-tau)$ since $t u^i$ is a unit. As $m>R$, the relative error is at most $m^(-tau)+2k H/n=o(1)$. The Lean argument gives its own threshold for a prescribed saving.

*Where direct substitution stops.* The order condition in the preceding paragraph is local at every prime. A large order modulo the entire modulus need not give this. For instance $3^r-1$ has order $r$ for base three but has the factor two of order one. The formal proof extracts a new modulus and step before invoking cancellation. Earlier work on this problem [8] already uses local orders under splitting hypotheses. The application to widths $K p$ there fixes $K$ and takes $p$ prime. Theorem 1 has a different restriction, on $g$, at general lengths.
#pagebreak()
= 8. Relative bounds and alternative tests

*Which divisors need additional work?* Write $Q=F/B$ and $N=L/o(B)$. If $F<=Q^a$ for a fixed integer $a>=1$, the qualitative absolute bound of Section 6 with exponent $a(C+1)$ gives $N^(C+1)<=L^(C+1)=O(Q)$, with a constant depending on $a,C$. This does not give a constant uniform in $a$.

There is a second instructive special case. Assume $M=F$, confinement over the full period and $gcd(B,Q)=1$. On indices divisible by $d=o(B)$, the residue modulo $B$ is fixed. By the Chinese remainder theorem the fractional orbit on these indices is a fixed translate of a multiplicative coset modulo $Q$, divided by $Q$. In fact, choose integers $r,s$ with $r Q+s B=1$. Then
$ (c 3^(d j))/F equiv (c r)/B + (c s 3^(d j))/Q mod 1. $
The coset has size $N$ since the order of $3^d$ modulo $F$ is $N$ and its component modulo $B$ is trivial. For $Q>1$ the multiplier $c s$ is a unit. By [13], for each fixed $epsilon>0$ a coset of size at least $Q^epsilon$ is equidistributed as $Q$ grows. It cannot avoid a translated open half-circle. This gives $N^(C+1)=O_C(Q)$ by taking $epsilon=1/(C+1)$, also covering bounded $Q$ since $N<=Q$. The proof uses a complete orbit and coprimality. Lemma 4 dispenses with both assumptions, permits $F divides M divides F^2$, and fixes one constant for all divisors. The divisor displacements in [14, §2] concern a counting problem and do not by themselves supply this estimate.

*Two parallel formulations [7].* They are unnecessary for Theorem 1. For $R=R_L$, $0<=X,A<=R$, let $P=binom(R+X,A)binom(R+A,X)$. The factorials of $R+X-A$ and $R+A-X$ have a product of constant three-adic valuation, since the arguments sum to $3^L-1$ and add without carries [15]. Consequently
$ v_3(P)=v_3(binom(R+X,X))+v_3(binom(R+A,A)). $
By Kummer's theorem these count carries against a string of ones. When $9 divides X$ and $A=X/9$, shifting off two zeros preserves the count. Thus $9 divides P$ exactly when $X$ contains a two. We treat this as an application of a classical identity.
#pagebreak()
= 9. The second moment and the limits of the claims

*The moment identity.* For $0<=r<q$ set $h(r)=min(r,q-r)$, $P(r)=r(q-r)$, and $D(r)=max(3h(r)-q,0)$. Substitution in each of the three intervals cut out by $q/3$ and $2q/3$ gives
$ 8h(r)^2 + P(3r mod q)=2q h(r) + P(r)+2q D(r). $
Summing over a full orbit $r_i=3^i z mod q$ cancels the two sums of $P$. Thus $4 sum h_i^2-q sum h_i=q sum D_i$, where subscripts denote evaluation at $r_i$. This identity is elementary. It detects entry into the open middle third.

*Why a strict positive gap needs more.* For integers $q>1$, $z,c>=1$, assume $gcd(z,q)=1$, $L=o(q)$, $3^L=1+2q c$ and $D=sum D_i>0$. The parity of $floor(3^i z/q)$ changes exactly on a middle-third hit, and returns after $L$ steps. Choose two hits $i<j$ with $m=j-i$. Since $h_(i+1)=D_i$ at a hit and $h_(k+1)<=3h_k$, we have
$ q+D_j<=3^m D_i, quad q+D_i<=3^(L-m) D_j. $
Multiplication gives $q+D_i+D_j<=2c D_i D_j$. If the two positive values coincide, equality would imply $q=(3^m-1)D_i$. Since $D_i=h_(i+1)$ is coprime to $q$, this forces $D_i=1$ and $o(q)<=m$, a contradiction. Otherwise use $4D_i D_j<(D_i+D_j)^2$. In either case $2(q+D)<c D^2$, by monotonicity of $c t^2-2t$ for $t>=2$. This proves a separation conditional on a hit [7, #raw("dw_gap")]. It cannot force the first hit.

*Attribution and limits.* The estimate emphasized here is the simultaneous divisor statement with the precise hypotheses of Lemma 4. We have not identified that full statement in the works compared. This is a limited literature assessment, not a claim of first discovery. Fixed prime support and fixed-prime valuations [16, 17] address different restrictions. The two-digit and base-47 results [19] address different domains. Results for almost all prime denominators [20] do not cover arbitrary composite moduli.

*Disclosure.* Liuning Peng directed the research and selected the questions. OpenAI Codex contributed substantially to mathematical arguments, formalization, automated checks, literature searches, drafting and revision. The author’s earlier unpublished manuscript on a constructed family is not used. Sections 6–9 are expository comparisons, outside the two bundled Lean replays. This preprint has not undergone peer review.
#pagebreak()
= References and proof records
#set text(size:10.2pt)
#set par(leading:.51em,spacing:.55em)
[1] OEIS Foundation. #link("https://oeis.org/A402459")[A402459], digit shifts of squares in base $n$.

[2] YizhiJiao. #link("https://github.com/lefttosolve2/open-math-agents/pull/170900")[Repeated ternary blocks in OEIS A402459], reduction R2.

[3] A. Rotkiewicz. #link("https://doi.org/10.4064/aa-42-2-163-187")[Applications of Jacobi's symbol to Lehmer's numbers]. Acta Arith. 42 (1983), 163–187.

[4] W. Ljunggren. #link("https://msleziak.com/temp/Ljunggren.pdf")[Noen setninger om ubestemte likninger], Norsk Mat. Tidsskr. 25 (1943), 17–20. See Y. Bugeaud and P. Mihăilescu. #link("https://doi.org/10.7146/math.scand.a-15038")[On the Nagell–Ljunggren equation]. Math. Scand. 101 (2007), 177–183.

[5] J. Bourgain and M.-C. Chang. #link("https://doi.org/10.1016/j.crma.2004.08.007")[Sum-product theorem and exponential sum estimates in residue classes with modulus involving few prime factors]. C. R. Math. 339 (2004).

[6] L. Peng. #link("https://gist.github.com/Magicalliuning/65c3df25a97c2ff3650739a8255c3ac2/80d19a6c644d5aa85d1c4765af924dc30fa6808f")[Repeated-block note] and #link("https://github.com/lefttosolve2/open-math-agents/pull/298336")[Lean proof of R2.H2].

[7] L. Peng. #link("https://gist.github.com/Magicalliuning/0cfaeb13480c40a73a6a8f9fc1922da9/f4b47a37b433d1b422a6762fe938df672291b60d")[A402459 R2.H1, five Lean studies], version f4b47a3 (2026).

[8] steven-khimba. #link("https://github.com/steven-khimba/open-math-agents/blob/fb7ca25c2f1561f5f3e49b4a816b192ec280513f/research/oeis-a402459/notes/periodic-words.md")[Repeated ternary words], #link("https://github.com/steven-khimba/open-math-agents/blob/fb7ca25c2f1561f5f3e49b4a816b192ec280513f/research/oeis-a402459/lean/repeated-jacobi.lean")[Jacobi formalization], #link("https://github.com/steven-khimba/open-math-agents/blob/fb7ca25c2f1561f5f3e49b4a816b192ec280513f/research/oeis-a402459/notes/denominator-period.md")[denominator periods] and #link("https://github.com/steven-khimba/open-math-agents/blob/fb7ca25c2f1561f5f3e49b4a816b192ec280513f/research/oeis-a402459/notes/allocation-denominator-orders.md")[allocation denominators]. Git commit fb7ca25 (2026).

[9] ruben-deev. #link("https://lefttosolve.com/api/desk/board?problem=oeis-a402459&since=693227")[Reduced roots and the example (57,83)], Left to Solve, A402459 board.

[10] L. Peng. #link("https://gist.github.com/Magicalliuning/ffc8d7d0d1f2244fdb8910dcae22e5ae/6060749d36bf85bb0f0223304becb2e096946949")[Long legal segments require four large common factors]. Research notes 01 and 02, 12 December 2026. See also #link("https://gist.github.com/Magicalliuning/8019dba1e8dc2e9f7a01dd059722eb55/2d7b07db1575732edd1bb42c93c4d4041450081e")[the two central periods].

[11] J. Bourgain. #link("https://doi.org/10.1016/j.crma.2007.01.019")[Sum–product theorems and exponential sum bounds in residue classes for general modulus]. C. R. Math. 344 (2007), 349–352, Theorem 2.

[12] A. Rahm, N. Solomon, T. Trauthwein and B. Weiss. #link("https://doi.org/10.2478/udt-2020-0011")[The distribution of rational numbers on Cantor's middle thirds set]. Unif. Distrib. Theory 15 (2020), 73–92, §6.2.

[13] J. Bourgain. #link("https://doi.org/10.1007/BF02807410")[Exponential sum estimates over subgroups of $ZZ_q^times$, $q$ arbitrary]. J. Anal. Math. 97 (2005), 317–355. See also [11, p. 351, Remark 2].

[14] Mira. #link("https://hexagonmath.org/pdf/2612.03347v1")[Counting rational points in the middle-third Cantor set]. Hexagon 2612.03347v1 (2026), §2.

[15] E. Rowland. #link("https://ericrowland.github.io/papers/Binomial_coefficients%2C_valuations%2C_and_words.pdf")[Binomial coefficients, valuations, and words], Theorem 1 (Kummer).

[16] B. Li, R. Li and Y. Wu. #link("https://arxiv.org/abs/2204.07357")[Rational numbers in $times b$-invariant sets], arXiv:2204.07357.

[17] S. D. Kominers. #link("https://arxiv.org/abs/2604.11282")[A fixed-prime criterion for reciprocals in missing-digit sets], arXiv:2604.11282. See also I. E. Shparlinski, #link("https://doi.org/10.1017/S0004972720000386")[On the arithmetic structure of rational numbers in the Cantor set].

[18] L. Peng. #link("https://doi.org/10.5281/zenodo.25532145")[Short periods in the ternary square digit-shift problem], v1, Zenodo (2026).

[19] A. K. Malek. #link("https://doi.org/10.5281/zenodo.24917401")[Two-digit squares that remain square after a digit shift] and #link("https://doi.org/10.5281/zenodo.25321101")[Arbitrarily long squares that remain square after a base-47 digit shift]. Zenodo (2026).

[20] I. E. Shparlinski and W. Steiner. #link("https://arxiv.org/abs/1205.5673")[On digit patterns in expansions of rational numbers with prime denominator], arXiv:1205.5673.

