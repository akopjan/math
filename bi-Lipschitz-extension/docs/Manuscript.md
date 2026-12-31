# Extending a bi-Lipschitz map from a Euclidean Delone set

**Arseniy Akopyan · Mathematical manuscript for the Lean project · v0.1.0**

This is an informal argument. The accompanying Challenge records its conclusion. No verification of the proof by Lean is claimed. Bibliographic sources, the relationship to the existing theorem and the preparation history are in the README and metadata.

## 1. Statement and scope

Let $n\ge2$, $H\ge1$ and $D>0$. There is $C=C(n,H,D)\ge1$ with the following property. Let $r,R>0$, $R/r\le D$, and let $S\subset E=\mathbb R^n$ satisfy

* $|s-s'|\ge r$ for distinct $s,s'\in S$,
* for each $x\in E$ some $s\in S$ satisfies $|x-s|\le R$.

Suppose $f:S\to E$ satisfies
$$
|s-s'|\le H|f(s)-f(s')|,\qquad |f(s)-f(s')|\le H|s-s'|.
$$
Then there is a homeomorphism $F:E\to E$ extending $f$ and satisfying these two inequalities with $C$ in place of $H$ on all pairs in $E$.

A map satisfying both inequalities with $L\ge1$ will be called $L$-bi-Lipschitz, with no surjectivity implicit. We write $|x|$ for Euclidean length, $r_\infty(x)=\max_i|x_i|$ for the cube norm and $B^m,I^k$ for the open Euclidean unit ball and open cube $(-1,1)^k$. $I^0$ is a point. Products can use the maximum of the two metrics. All changes between these norms cost at most dimensional factors, since $r_\infty\le|\cdot|\le\sqrt n\,r_\infty$. The symbol $\lesssim$ allows only the fixed parameters of the current lemma. All neighborhoods are open unless explicitly closed.

We first replace a map satisfying
$$
H^{-1}|x-y|-\delta\le|\theta(x)-\theta(y)|\le H|x-y|+\delta \tag{1}
$$
by an ambient bi-Lipschitz homeomorphism at distance $O_{n,H}(\delta)$. The work is a local correction in transverse balls, including the case where the given map already fixes the ends of a product. Finally we move two discrete systems of points.

### Why uniform separation alone is insufficient

For $j\ge1$ put $T_j=10^j$, $c_j=100T_j e_1$. Choose a maximal 1-separated set $A_j$ on $|x-c_j|=T_j$. It is finite by compactness, and its closed unit balls cover that sphere. Add the points $c_j+2(x-c_j)$ for $x\in A_j$, and swap each paired inner and outer point. Take the union of all clusters. This set is 1-separated and has arbitrarily large empty balls. Within one cluster distances on either sphere change by a factor 2 or $1/2$, and between spheres they are unchanged since $|u-2v|=|2u-v|$ for $|u|=|v|$. Across clusters with larger radius parameter $T$, the center distance is at least $90T$, and both distances differ from the center distance by at most $2.2T$. Thus the involution is 2-bi-Lipschitz.

If an ambient $L$-bi-Lipschitz homeomorphism extended it, the entire sphere of radius $2T_j$ would map into the closed ball of radius $T_j+2L$ about $c_j$, since the outer samples form a 2-net on that sphere. An inner sample maps to radius $2T_j$. For $T_j>2L$, the outward ray from this image misses the image of the outer sphere. Its inverse image is a continuous path starting at radius $T_j$ and escaping every bounded set, impossible by the intermediate value theorem. This single set rules out even existence without a uniform bound. Relative density is a necessary restriction for the universal assertion in this form. Particular sparse sets can of course admit extensions.

## 2. Elementary tools

### 2.1 Compactness at vanishing additive error

Suppose $g_i(0)=0$ and (1) holds with common $H$ and $\delta_i\to0$ on domains eventually containing each fixed closed ball. Restrict to the countable rational vectors. Extend maps arbitrarily by zero off their domains. Each evaluation sequence is bounded by the upper estimate and finitely many exceptional values. Successive extractions and the diagonal subsequence give convergence at every rational vector. Passing both inequalities to the limit and completing gives an $H$-bi-Lipschitz map $g$ on $E$. On a closed ball, use a finite rational $\eta$-net in a slightly larger ball. The uniform error there is bounded by the maximum error at the net points plus $2H\eta+\delta_i$. This proves local uniform convergence and does not require the $g_i$ to be continuous.

### 2.2 The ball image estimate

If $g:U\to E$ is $L$-bi-Lipschitz on an open set and $\overline B(x,s)\subset U$, then
$$
B(g(x),s/L)\subset g(B(x,s)). \tag{2}
$$
In particular it is open. For $U=E$ either let $s\to\infty$ or use completeness to conclude surjectivity.

Here are details avoiding an appeal to invariance of domain. Inside $B(x,s)$ choose a closed cube $Q$ of positive volume with positive boundary margin. For a fixed $v$ and small $a>0$ put $u_a(z)=(g(z+av)-g(z))/a$. Then
$$
\tfrac12|u_a(z+av)-u_a(z)|^2
=|u_a(z+av)|^2+|u_a(z)|^2-2|u_{2a}(z)|^2 .
$$
Integrate over $Q$. Replacing the translated cube by $Q$ costs $O_v(a)$, as the symmetric difference lies in finitely many strips of thickness $a|v|$ and $|u_a|\le L|v|$. Thus the nonnegative left integrals sum to a finite number for $a=2^{-j}$ and large $j$, by telescoping the two energy terms. They tend to zero. Replacing $z$ by $z+aw$ in the left integral costs $O_{v,w}(a)$ by the same strip estimate.

Enumerate rational pairs $(v,w)$. For the first $i$ pairs choose a decreasing dyadic $a_i\to0$ so the sum of these shifted squared differences has mean $<1/i$ over $Q$ and is defined throughout it. Some $z_i\in Q$ has sum $<1/i$. By 2.1, a subsequence of $(g(z_i+a_i u)-g(z_i))/a_i$ converges on bounded sets to an $L$-bi-Lipschitz map $A$ fixing zero. Its second difference $A(w+2v)-2A(w+v)+A(w)$ vanishes for rational $v,w$, hence everywhere. The midpoint identity gives additivity and real linearity by continuity. Equal finite dimensions give invertibility.

For some $i$, $z=z_i$ and $a=a_i$ satisfy $|x-z|+a<s$, and the error from $A$ on the unit sphere is $<1/(2L)$. Thus the normalized map
$$
\xi\longmapsto \frac{g(z+a\xi)-g(z)}{|g(z+a\xi)-g(z)|}
$$
is homotopic to the sphere homeomorphism $\xi\mapsto A\xi/|A\xi|$, by normalizing the straight interpolation. A sphere homeomorphism cannot extend to a ball, since composing with its inverse would be a retraction. Extendibility is invariant under a sphere homotopy by inserting that homotopy in $1/2\le |u|\le1$ and using the scaled extension in the half ball. Move $(z,a)$ linearly to $(x,s)$. The moving balls stay inside $\overline B(x,s)$ and injectivity keeps the denominators positive. Move the subtracted value from $g(x)$ to any $y$ with $|y-g(x)|<s/L$. The boundary denominator stays positive. If $y$ were omitted by $g(B(x,s))$, normalizing $g-y$ on the closed ball would extend the final sphere map. This proves (2).

For the no-retraction fact, a retraction followed by the antipodal map has no fixed point. The ball is homeomorphic to a simplex by rays from the barycenter. In its affine span, the boundary distance in a unit direction $u$ with coordinate sum zero equals $1/((n+1)\max_i(-u_i))$, a positive continuous function. For a continuous fixed-point-free self-map $T$ of the simplex, label a vertex $x$ of each successive barycentric subdivision by an index $i$ with $x_i>T_i(x)$. A label with $x_i=0$ is excluded. In any such subdivision the number of fully labeled top simplices is odd. Induct on dimension, starting with a vertex. Count incidences of top simplices with facets carrying exactly labels $0,\ldots,n-1$. Interior facets occur twice and the boundary count is odd by induction on the face opposite $n$. Each fully labeled simplex contributes one, each other contributes zero or two. The subdivision facts used here follow from flags of nonempty faces. A missing intermediate rank has two completions (including a missing bottom singleton); a missing top rank has one completion per incident old top simplex. Boundary faces get the same flag subdivision. The mesh contracts by at most $n/(n+1)$, since the barycenters of two nested faces differ by at most this fraction of the old diameter. A convergent subsequence of fully labeled simplices of shrinking mesh gives $x_i\ge T_i(x)$ for every $i$, hence a fixed point. This proves the elementary topological input.

### 2.3 Three estimates for later use

1. If $u$ has Lipschitz constant $q<1$, $x\mapsto x+u(x)$ has upper and lower factors $1+q,1-q$. To hit $y$ solve $x=y-u(x)$ by contraction on the complete space. More generally, if $F(x+v)=F(x)+Av+e(v)$ on $|v|\le b$, $e(0)=0$, $\|A^{-1}\|\le M$ and $\operatorname{Lip}e\le1/(2M)$, then every $y$ within $b/(2M)$ of $F(x)$ has a unique preimage there. The map $v\mapsto A^{-1}(y-F(x)-e(v))$ preserves that closed ball and contracts by $1/2$. The lower distance factor is $1/(2M)$.
2. A homeomorphism of an open set onto itself, equal to the identity near its boundary and bi-Lipschitz there and throughout the set with bound $K$, extends by identity with the same bound. Use the first boundary intersection of a segment from an interior to an exterior point and pass to a limit from within. Repeat for the inverse. For disjoint open supports, a segment joining distinct supports can be split at the first exit and last entrance, whose endpoints are fixed. This also works for infinitely many supports.
3. If displacements at $x,y$ are at most $A\epsilon s(x),A\epsilon s(y)$ and $|x-y|\ge c\max(s(x),s(y))$, the image distance differs from $|x-y|$ by at most $(2A\epsilon/c)|x-y|$. We take $\epsilon\le c/(4A)$ when using this observation.

## 3. Filling a cubical hole

**Lemma.** Fix $0<b<1/4$ and $L\ge1$. An $L$-bi-Lipschitz map $g$ on $1-b<r_\infty<1+b$ with displacement at most $\epsilon$ admits, for all sufficiently small $\epsilon$, a map on $r_\infty<1+b$ agreeing with $g$ for $r_\infty>1-\sigma$, where $\sigma=b/100$. It is uniformly bi-Lipschitz and has displacement at $x$ at most $A\epsilon r_\infty(x)$, with constants depending only on $b,L$ and dimension. Agreement on the inner part of the original collar is not required.

Use the cube norm throughout. Put $\lambda=1-25\sigma$ and $g_t(x)=t g(x/t)$ for $\lambda\le t\le1$. These maps are $L$-bi-Lipschitz on $W=\{|r_\infty-\lambda|<10\sigma\}$, because $1-35\sigma>1-b$ and $(\lambda+10\sigma)/\lambda<1+b$. They have displacement at most $\epsilon$.

Let $\eta$ be one on $|r_\infty-\lambda|\le2\sigma$, zero for $|r_\infty-\lambda|\ge4\sigma$, and linear in between. Given $s<t$ with $0<t/s-1\le\sigma/16$ put
$$
B(x)=x+(t/s-1)\eta(x)x .
$$
The map $\eta(x)x$ has Lipschitz constant at most $1+1/\sigma$. For two points with at least one in the support, take the factor $x$ in the cutoff difference at that point, whose norm is at most one. Thus $B$ has bi-Lipschitz constant at most two and is onto by 2.3. It preserves $W$, fixing its complement.

On $g_t(W)$ set $\widetilde B=g_t B g_t^{-1}$ and extend by identity. This support is compactly contained in the open set $g_t(W)$ by (2), so 2.3 gives bound $2L^2$. Moreover $g_t(W)$ contains the support of $B$ when $\epsilon<\sigma/L$, by applying (2) in the cube norm to the ball of radius $2\sigma$ at each point of the support. The proof of (2) works in this norm as well, identifying the sphere by rays, or one may decrease the threshold by norm equivalence.

Define $T_{s,t}=B^{-1}\widetilde B$. For $y=g_t(x)$, we have
$$
|\widetilde B(y)-B(y)|_\infty
\le |g_t(Bx)-Bx|_\infty+|B(x)-B(g_t(x))|_\infty\le3\epsilon.
$$
Outside $g_t(W)$ both maps are the identity. Hence $T_{s,t}$ has displacement at most $6\epsilon$, distortion at most $4L^2$ and support in $|r_\infty-\lambda|\le5\sigma$. Crucially, for $|r_\infty(x)-\lambda|<\sigma$, $B$ is dilation by $t/s$ both at $x$ and at $g_s(x)$. Therefore
$$
T_{s,t}g_t(x)=B^{-1}g_t((t/s)x)
=B^{-1}((t/s)g_s(x))=g_s(x). \tag{3}
$$
This identity uses no linear interpolation of a general bi-Lipschitz map.

Use 512 equal parameter steps in decreasing order from 1 to $\lambda$. Their relative increments are at most $25\sigma/(512\lambda)<\sigma/16$. Compose the corresponding $T_{s,t}$ in application order to get $T$. It has displacement $\le3072\epsilon$ and distortion $\le(4L^2)^{512}$. On the original collar put $G=Tg$. It is $g$ for $r_\infty>1-\sigma$, by the support estimate, and equals $\lambda g(x/\lambda)$ within $\sigma$ of radius $\lambda$ by (3).

On $\lambda^{j+1}\le r_\infty(x)\le\lambda^j$, $j\ge0$, use $\lambda^jG(\lambda^{-j}x)$, fix zero and retain $g$ for $r_\infty\ge1$. These formulas agree on the enlarged consecutive intervals
$$
\lambda^j(\lambda-\sigma/4,\ 1+\sigma/4)
$$
where they overlap. Indeed the argument at the larger scale lies in the inner $\sigma$-collar and at the smaller scale in the outer $\sigma$-collar. The filling has relative displacement at most $A\epsilon$ with $A=3073/\lambda$. If the distance of two points is $<(\sigma/16)$ times the larger radius, they lie in a common enlarged annulus or in the unchanged outer collar (choose the fundamental interval containing the larger radius). Otherwise apply 2.3(3), decreasing $\epsilon$ once more. This proves the lemma.

## 4. A bounded smooth map regular on the dyadic faces

Fix $m\ge1$, write $u=(x,t)$, $t=u_m>0$, and tile $\mathcal H^m$ by
$$
Q_{a,\nu}=(a\nu+[0,a]^{m-1})\times[a,2a],
\qquad a=2^j,\quad j\in\mathbb Z,\quad \nu\in\mathbb Z^{m-1}.
$$
Every point lies in such a cube by taking the integer part of $\log_2 t$ and the integer parts of $x_i/a$. Distinct interiors are disjoint. The tiling is locally finite at positive height. Boundaries need not be conforming.

Put $X_i=t\partial_i$, and $XP=[X_1P,\ldots,X_mP]$. We will construct a smooth $P:\mathcal H^m\to B^m$ with $\sup|P|<3/4$ such that

1. $\sup t^l\|D^lP\|<\infty$ for every integer $l\ge0$,
2. there are $c,M>0$ for which $(XP)^{-1}$ exists and has norm $\le M$ throughout the open $ca$-neighborhood of every $\partial Q_{a,\nu}$,
3. near $p=e_m$ the map equals
$$
\phi(u)=2(u+e_m)/|u+e_m|^2-e_m. \tag{4}
$$

Only finitely many rounds of the following operations will be used. A field is called bounded in scaled coordinates if it satisfies condition 1. Equivalently on each strip $t\asymp a$ the derivatives in the variables $u/a$ are uniformly bounded, since $\partial_{u_i/a}=a\partial_{u_i}$. Products and smooth compositions with arguments in a compact subset of the smooth domain preserve these bounds by the chain rule at each order. In particular this applies to matrix inversion when the inverse norm is uniformly bounded. Locally finite operations in disjoint strips with a common bound per order satisfy the same estimates. This observation avoids any assertion of convergence of derivatives of a sequence of oscillations.

Maintain an auxiliary matrix $A$, bounded in scaled coordinates with uniformly bounded inverse. The equation $XP=A$ on an open set will be preserved by every operation. Initially cut off $\phi$ in a small ball about $p$ with a smooth function equal to one near $p$, small enough that $|P|<1/4$. Interpolate $A$ between $tD\phi$ near $p$ and the constant $D\phi(p)$ outside the ball. Since $D\phi(p)$ is a nonsingular reflection times a scalar and $tD\phi$ is close to it there, the interpolated matrix is uniformly invertible. The bounds follow by compact support of the changes to the constant fields.

### 4.1 A periodic velocity

Fix a normal index $q$ and a distinct tangential index $j$. Given a bounded range $|w|\le K$ in $\mathbb R^m$, construct a smooth 1-periodic function $U(w,s)$ with mean $w$ in $s$, satisfying $U(e_j,s)=e_j$, such that $U_j+iU_q$ avoids $(-\infty,0]$. Enlarge $K$ to include $e_j$.

Take a smooth periodic angle with values in $[-2\pi/3,2\pi/3]$ and disjoint nonempty constant intervals at $0,2\pi/3,-2\pi/3$. For example take two disjoint smooth bumps in $(0,1)$ with plateaus equal to one, multiply their difference by $2\pi/3$ and extend periodically. The usual smooth step from $0$ to $1$ is $b(v)/(b(v)+b(1-v))$ with $b(v)=\exp(-1/v)$ for $v>0$ and zero otherwise. Products of two rescaled steps supply the bumps. Let $d$ be the exponential of $i$ times the angle, $d_l$ its three plateau values, $d_0=\int_0^1 d(s)\,ds$, and $\beta_l$ smooth nonnegative periodic functions supported inside the corresponding plateaus and normalized to integral one.

For $z=w_j+iw_q$ use
$$
V(z,s)=d(s)\left(1+\sum_{l=1}^3
\left(K+3+\tfrac23\operatorname{Re}((z-d_0)\overline{d_l})\right)\beta_l(s)\right).
$$
All coefficients are positive even on a neighborhood of the specified compact range. The mean equals $z$ since $\sum d_l=0$ and $\sum\operatorname{Re}(v\overline{d_l})d_l=3v/2$, the latter following by expanding real parts and using $\sum d_l^2=0$. For $|z-1|<1/4$, blend $V$ with the constant $z$ by a smooth cutoff in $|z-1|^2$, equal to the constant near 1. This preserves the mean. Both arguments are in $(-\pi,\pi)$ and differ by less than $\pi$ (the argument of $z$ has absolute value below $\pi/6$). Their convex combinations therefore avoid the slit. Use this complex function as $U_j+iU_q$ and leave all other components equal to those of $w$.

The primitive $W(w,s)=\int_0^s(U(w,v)-w)\,dv$ is 1-periodic by the mean condition. Its derivatives of every order in both variables are bounded on the given compact $w$-range and all real $s$. Explicitly $U-w$ is a finite sum of products of smooth functions of $w$ and fixed functions of $s$. Integrate these latter functions by the one-dimensional fundamental theorem and use periodicity. This also proves smoothness without differentiating a parameter integral.

### 4.2 Tangential operations

In strips $t\asymp a$, let $0\le\chi\le1$ be a smooth cutoff supported away from the strip boundaries, with uniform scaled derivative bounds. Set $w=A^{-1}X_jP$, choose $K$ as above, and for a fixed large integer $N$ set
$$
P'=P+\frac{a\chi}{Nt}A W(w,Nu_j/a).
$$
Here $a$ is constant on each strip, including when $j=m$. Differentiating the fast argument gives exactly
$$
XP'=XP+\chi A(U-w)e_j^\top+E,\qquad
\|E\|_\infty\le C/N. \tag{5}
$$
For example the $i$th error column equals
$$
N^{-1}\left[X_i((a\chi/t)A)W+(a\chi/t)A(D_w W)X_i w\right].
$$
Uniform bounds follow from 4.1 and the previous scaled derivative bounds. Higher scaled derivatives remain finite for fixed $N$ even though they can grow with $N$.

Let $B$ equal the identity except for columns $j,q$ given respectively by $U$ and $-U_q e_j+U_j e_q$. Define
$$
A'=A[I+\chi(B-I)]+E. \tag{6}
$$
Expanding along the unchanged columns gives determinant $|1-\chi+\chi(U_j+iU_q)|^2$ for the bracketed matrix. This is positive, since a zero would put the complex component on the slit. The parameters $|w|\le K$, $s\bmod 1$, $\chi\in[0,1]$ are compact, so its inverse has a uniform norm bound $M_1$. If $\|A^{-1}\|_\infty\le M_2$, choose $N$ with $C/N<1/(2M_1M_2)$. The lower singular value of $A'$ is then at least $1/(2M_1M_2)$, by the triangle inequality. The same estimate along the additive perturbation path preserves the determinant sign.

Where $\chi=1$, column $j$ in (5) is $Aw+A(U-w)+E_j=AU+E_j=A'_j$. For $i\ne j,q$ the two columns acquire the same error, so $X_iP'-A'_i=X_iP-A_i$. On an open set where $XP=A$, we have $w=e_j$ identically. Thus $W=0$, $B=I$, and the differentiated perturbation is zero, including $E$. The full data there are unchanged. The change in $P$ has norm $O(1/N)$.

### 4.3 Normal completion

Apply 4.2 to each $j\ne q$ with the same region of equality $\chi=1$. All tangential equations now hold there. Inside that region, near $u_q=c_0$, put
$$
P_*=P+\frac{u_q-c_0}{t}V,\qquad V=A_q-X_qP .
$$
Writing $l=(u_q-c_0)/t$, we have $X_i l=\mathbf1_{i=q}-l\mathbf1_{i=m}$. Hence
$$
X_i P_*-A_i=l(X_iV-\mathbf1_{i=m}V).
$$
For $|u_q-c_0|<da$ this is $O(d)$ uniformly, even when $q=m$. Choose $d$ so that $\|XP_*-A\|<1/(2\|A^{-1}\|_\infty)$. With a smooth cutoff $\psi$ supported in this region and equal to one on a narrower open strip, put
$$
P'=P+\psi(P_*-P),\qquad A'=A+\psi(XP_*-A).
$$
The inverse bound and orientation follow as in 4.2. On the narrower strip $XP'=A'$. In the transition region the extra term $(P_*-P)X_i\psi$ need not be small. It is not part of $A'$, and no derivative equation is needed there except on previously regular open sets. On any such set $V$ and its derivatives vanish identically, so both fields are exactly unchanged. The change of $P$ is $O(d)$ and all scaled derivatives remain bounded for fixed $d$.

### 4.4 Order of operations

Treat first $q=m$, simultaneously around every level $t=a$ in disjoint strips $3a/4<t<5a/4$. Choose identical rescaled cutoffs equal to one on smaller strips, and common frequencies and normal widths. Obtain $XP=A$ on $|t-a|<ha$ for some $0<h<1/8$.

Next for each $q<m$, work simultaneously in the disjoint slabs $a<t<2a$. Take the tangential cutoff equal to one on $1+h/4\le t/a\le2-h/4$, vanishing near both ends. Make the normal completions around all $u_q=la$, $l\in\mathbb Z$, in disjoint strips of width less than $a/4$, supported where the tangential cutoff is one. Take their cutoffs equal to one on $1+h/2\le t/a\le2-h/2$ and $|u_q-la|<h_q a$, with $h_q>0$ uniform. Such product cutoffs have the stated scaled bounds. The horizontal collars cover the rest. Open regular regions for earlier coordinates persist, also at intersections. For $m=1$ no tangential operation is required.

The number of rounds is finite. In each, choose the increment of $P$ smaller than $1/(4(m^2+1))$, possible by first increasing the tangential frequencies and then decreasing the normal widths. Thus $\sup|P|<3/4$. Taking a sufficiently small positive fraction of the minimum of $h,h_q$ covers even neighborhoods on both sides of every closed cube face. The original regular neighborhood of $p$ survives. This proves all three assertions without an immersion existence theorem.

## 5. Correction on a product

**Lemma.** Fix $m+k=n$, $m\ge1$, $L\ge1$ and $0<\rho<1$. Given $h:B^m\times I^k\to\mathbb R^n$ which is $L$-bi-Lipschitz, has displacement $\le\epsilon$, and fixes all $(a,z)$ with $r_\infty(z)>1-\rho$, there exist $\alpha>0$, $K,A<\infty$ and $\epsilon_0>0$ depending only on the fixed parameters such that for $\epsilon\le\epsilon_0$ a global $K$-bi-Lipschitz homeomorphism $V$ has the following properties:
$$
V=h\text{ on }\alpha B^m\times I^k,\qquad V=\mathrm{id}\text{ off }B^m\times I^k,\qquad
\sup |V-\mathrm{id}|\le A\epsilon .
$$
For $k=0$ there is no end condition. Constants are chosen before $h$ and $\epsilon$.

### 5.1 A unique lift on the collars

Take $P$ of Section 4. Near the faces put $\Psi(u,z)=(P(u),z)$. For $u$ within $ca$ of the boundary of a tile of side $a$ (decrease $c<1/8$), $t=u_m$ is comparable to $a$. In coordinates $v\mapsto u+tv$ the derivative of $P$ at zero has inverse norm at most $M$, and its norm is uniformly bounded. On $|v|\le1/4$ the normalized second derivative is bounded by a common $B$ since all heights there are $\ge3t/4$. Set $b_0=\min(1/8,1/(4M(B+1)))$. On $|v|\le b_0$ the error from the central derivative has Lipschitz constant $\le1/(2M)$ by the mean value inequality. By 2.3(1) the chart is bi-Lipschitz with common bound $K_0$, increasing $K_0\ge2M,1$ if necessary, and has inverse radius $b_0/(2M)$.

If $h(P(u),z)=(y,w)$ define $H(u,z)=(u',w)$ by solving $P(u')=y$ uniquely in $|u'-u|\le b_0t$. This is possible for $\epsilon<b_0/(4M)$. In the metric
$$
s_u((v,w),(\bar v,\bar w))=\max(|v-\bar v|/t,r_\infty(w-\bar w))
$$
the displacement is $\le K_0\epsilon$. This definition uses only the point $u$, independent of which face certified the inverse bound. For $s_u(X,Y)<b_0/4$ and both points in the face region, the inputs and outputs are in the common chart centered at $u$ when $K_0\epsilon<b_0/8$, since the second height differs by less than $b_0t/4$. Applying $\Psi H=h\Psi$ and both chart inequalities gives
$$
(K_0^2L')^{-1}s_u(X,Y)\le s_u(HX,HY)\le K_0^2L' s_u(X,Y), \tag{7}
$$
where $L'$ accounts for the fixed change of product norms. This proves agreement and continuity without any continuation of inverse branches along paths.

On the $z$-collar the unique lift is the identity. Define it by the identity there for every $u$, including beyond $I^k$. If $z$ is not in that collar, small displacement ensures $w\in I^k$. The first height remains positive.

### 5.2 Filling the boxes

For each tile $Q$ of side $a$ and center $c_Q$, normalize $Q\times[-1,1]^k$ by
$$
N_Q(u,z)=(2(u-c_Q)/a,z).
$$
Take $0<b<\min(1/8,c/(8\sqrt m),\rho/8)$. Throughout $1-2b<r_\infty(N_Q X)<1+2b$ either $u$ is within $ca$ of $\partial Q$ or $z$ is in the identity collar. Indeed, in the first-coordinate case every coordinate is at most $ba$ beyond the appropriate face and one is within $ba$ of an endpoint. Clipping to the cube and moving that coordinate to the endpoint costs at most $\sqrt m\,ba$. Heights lie in $[a/2,3a]$, so in these coordinates displacement is $\le C\epsilon$ by 5.1.

On the narrower width-$b$ collar use (7) for close pairs. To make the margin explicit, if either point has $r_\infty(z)\le1-\rho$, its normalized first coordinates have maximum norm within $b$ of one. For a second point at normalized distance $<b/2$, both are in the face region and their $z$ coordinates are inside $I^k$. Shrink this distance further to make $s_u<b_0/4$. If neither point satisfies this condition both are fixed. For $k=0$ every point uses the face argument. For farther pairs use 2.3(3) with unit scale. Hence one constant works on the whole normalized collar.

Apply Section 3 to $N_Q H N_Q^{-1}$ on this collar, and use the resulting map on the closed normalized box. The estimate on displacement converts back to
$$
s_u(X,HX)\le A_0\epsilon \tag{8}
$$
with $A_0$ uniform. All boxes retain their original values wherever $r_\infty(N_Q X)>1-\sigma$, $\sigma=b/100$. In particular all common boundaries agree, including partial faces of neighboring tiles of different sizes. If $r_\infty(z)>1-\sigma$, the map is unchanged and equal to the identity. Otherwise $A_0\epsilon<\sigma/2$ ensures the image remains in $I^k$. Similarly heights are positive.

We obtain a map on all $\mathcal H^m\times I^k$ satisfying (8) and
$$
K_1^{-1}s_u(X,Y)\le s_u(HX,HY)\le K_1s_u(X,Y)
\quad\text{if }s_u(X,Y)<c_1. \tag{9}
$$
For a common box this follows from its normalized estimate since $a\le t\le2a$. Otherwise the distance from each $u$-coordinate to its own box boundary is at most the separation of the two $u$-coordinates. For $c_1<1/4$ the two heights are comparable and both side lengths are $\ge 3t/8$. Taking $c_1<\min(\sigma/16,b_0/4)$ puts both points in the retained face collars. Thus (7) applies to both in one chart. No assertion that the fillings preserve each individual box is needed.

### 5.3 From scaled distances to Euclidean distances

The inversion (4) is an involution exchanging $\mathcal H^m$ and $B^m$. Write $a=\phi(u)$, $d(a)=1-|a|$, $\tau(a)=\min(1,2d(a))$. Define
$$
D(u,z)=(a,\tau(a)z),\qquad
Y=\{(a,b):|a|<1,\ r_\infty(b)<\tau(a)\}.
$$
$D$ maps the product homeomorphically onto $Y$, with inverse $(a,b)\mapsto(\phi(a),b/\tau(a))$. In the case $k=0$ this just gives $Y=B^m$. Direct expansion gives
$$
|\phi(u)-\phi(v)|=\frac{2|u-v|}{|u+p||v+p|},\qquad
1-|\phi(u)|^2=\frac{4t}{|u+p|^2}. \tag{10}
$$
If $|u-v|\le t/2$, then $|v+p|/|u+p|\in[1/2,3/2]$, and
$$
\tfrac13 d(a)|u-v|/t\le |a-\phi(v)|\le 2d(a)|u-v|/t.
$$
Also $d\le\tau\le2d$, $|\tau(a)-\tau(a')|\le2|a-a'|$. Thus in the maximum product metric, writing $X=(u,z), Y_1=(v,w)$,
$$
\tfrac13 d(a)s_u(X,Y_1)\le |DX-DY_1|\le6d(a)s_u(X,Y_1). \tag{11}
$$
Indeed the last coordinate difference is bounded by $2d(a)r_\infty(z-w)+2|a-a'|$, while $d(a)r_\infty(z-w)$ is at most that difference plus $2|a-a'|$. Conversely, if $|DX-DY_1|<\gamma d(a)$ with $\gamma<1/2$, use $|a+p|\ge d(a)$ and the inverse formula (10) to get
$$
|u-v|/t=\frac{2|a-a'||a+p|}{(1-|a|^2)|a'+p|}\le4\gamma,
\quad r_\infty(z-w)\le3\gamma.
$$

Set $V=DHD^{-1}$ on $Y$ and fix its complement. Its displacement is at most $6A_0\epsilon d(a)$ by (8) and (11). For pairs in $Y$ closer than $\gamma d(a)$, choose $4\gamma<c_1$ and $4K_1\gamma<1/4$. Then the input and output pairs are in the range of (11), since $t'/t\in[1/2,3/2]$ by (8), and the output scaled metric based at $u'$ differs by at most a factor two from that based at $u$. Also the output boundary distance is in $[d(a)/2,3d(a)/2]$ when $6A_0\epsilon<1/2$. Combining (9) and (11) gives both inequalities with a uniform constant.

If the other point $(a',b')$ is outside $Y$ yet within $\gamma d(a)$, then $|a'|<1$ and $r_\infty(b')\ge\tau(a')$. Hence $r_\infty(b)\ge\tau(a)-3\gamma d(a)$. Taking $3\gamma<\sigma$ puts $b/\tau(a)$ in the fixed collar, so both points are fixed. For $k=0$ this case is impossible. For all remaining pairs invoke 2.3(3) with $s(a,b)=d(a)$ inside $Y$ and zero outside, choosing $\epsilon$ small enough. Thus $V$ is globally bi-Lipschitz and is onto by (2). Its support lies in the closed product.

Finally $p$ is on a horizontal face. A fixed neighborhood of $p$ lies in retained face collars on both sides of $t=1$ and in $\{P=\phi\}$. Choose $0<2\alpha<1/2$ so $\phi^{-1}(2\alpha B^m)$ lies in this neighborhood. On the compact smaller core the distance to its complement is positive. By (8) and $\epsilon<\alpha$, if $|a|<\alpha$, the lift and its image remain in that neighborhood and both first-coordinate images have $\tau=1$. The identity $\Psi H=h\Psi$ now gives $V=h$ there, uniformly in $z$. This proves the product lemma.

## 6. Finite faces and the whole lattice

Write $N_b(A)$ for the union of open cube-norm balls of radius $b$ about $A$. A unit lattice face has each coordinate either an integer point or a unit interval with integer endpoints. Its dimension is its number of variable coordinates. Its boundary is the union of its proper subfaces.

### 6.1 A finite correction

Let $K$ be a union of proper faces of a single closed unit cube, including their subfaces. Fix $\eta>0,L\ge1$. Given $L$-bi-Lipschitz $h$ with displacement $\le\epsilon$ on $N_\eta(K)$, there are $b>0$, $A,K_0<\infty$ and $\epsilon_0>0$ depending only on $n,L,\eta$ such that for $\epsilon\le\epsilon_0$ there is a global $K_0$-bi-Lipschitz homeomorphism $v$ of displacement $\le A\epsilon$ equal to $h$ on $N_b(K)$. The empty case is immediate.

Start with $v=\mathrm{id}$. At each step $w=v^{-1}h$ denotes the residual on the original domain. If $v$ has distortion $J$ and displacement $A'\epsilon$, then $w$ has distortion at most $JL$ and displacement at most $(1+A')\epsilon$, because the inverse of a bijection has the same displacement supremum. Correcting $w$ by a homeomorphism $V$ means replacing $v$ by $v\circ V$, so the new residual is $V^{-1}w$. Its fixed set includes every point where $V=w$.

For vertices use disjoint Euclidean balls of radius $\min(1/8,\eta/2)$ and Section 5 with $k=0$ after rescaling. Agreement on the smaller balls gives a fixed positive cube-neighborhood width by norm equivalence.

Inductively suppose the residual fixes $N_\gamma$ of the lower skeleton, $0<\gamma\le\min(\eta,1/8)$. For a $k$-face, $1\le k\le n-1$, translate and permute coordinates to use the product
$$
B^{n-k}(0,b_1)\times(d,1-d)^k,\qquad
d=\gamma/16,\qquad b_1=d/8.
$$
These products are in $N_\eta(K)$. Each has distance at least $d$ from every other entire $k$-face with different varying coordinates and from every lower-dimensional face: some of its varying coordinates is fixed at an endpoint on that face. For equal varying-coordinate sets and different faces, the fixed coordinates differ by one somewhere, giving distance $\ge1-b_1$. Their closures are disjoint and they miss a smaller neighborhood of the old skeleton.

Normalize by transverse scale $b_1$, longitudinal scale $1/2-d$ and translation of the longitudinal center. The residual is the identity on the $z$-collar of width $\rho=d$ in normalized coordinates because one longitudinal coordinate is then within $2d$ of the boundary. The normalization multiplies the displacement by at most $1/b_1$ and distortion by at most $(1/2-d)/b_1$ in product norms. Apply Section 5 and conjugate back. Join the corrections by identity outside the disjoint products, using 2.3(2).

The corrected residual is the identity on $N_{\gamma'}$ of the $k$-skeleton for any
$$
0<\gamma'<\min(d/4,\alpha b_1/(2\sqrt n)).
$$
Indeed, a point near a face with all longitudinal coordinates in $(d,1-d)$ is in its smaller transverse product, and otherwise it is within $d+\gamma'$ of a boundary face, with that correction equal to the identity. No other product reaches such points. Previously treated faces not contained in a $k$-face retain this width too.

A stage with correction distortion $J'$ and displacement $B'\epsilon$ changes the bounds for $v$ to $JJ'$ and $(A'+B')\epsilon$. Choose all radii and these upper bounds successively with the old bounds as inputs. Every use of Section 5 imposes a positive upper bound on $\epsilon$ multiplied by a fixed normalization factor. Take the minimum of the finitely many thresholds. All dimensions, orientations and face subcollections give only finitely many cases up to translation. This proves the finite correction.

### 6.2 Approximation by global models

For fixed $n,H,A,\epsilon>0$ with $H\ge1$, there exists $\delta_*>0$ such that every $\theta$ satisfying (1) with $0\le\delta\le\delta_*$ is within $\epsilon$ of some global $H$-bi-Lipschitz homeomorphism on any prescribed ball of radius $A$. The homeomorphism can depend on the ball. Otherwise translate counterexamples with $\delta_i\le1/i$ by their ball centers and subtract the value there. Section 2.1 gives a global $H$-bi-Lipschitz limit, onto by (2), approximating them uniformly on the ball, a contradiction. In particular no image-density hypothesis is needed.

### 6.3 Gluing

Let $\Sigma_k$ be the union of all closed $k$-faces of the unit lattice. For each face $\sigma$ select a model $G_\sigma$ from 6.2 on the Euclidean ball about its center of radius $4\sqrt n$, thus on $N_1(\sigma)$. The selection is simultaneous by choice and uses one threshold $\delta_*$. For $n\ge2$ fix small $\epsilon,\delta$ as explained below. We construct maps on $N_{b_k}(\Sigma_k)$ with distortion bounded by $J_k$ and error from $\theta$ bounded by $A_k\epsilon$, for positive widths and finite constants independent of the models.

At vertices use $b_0=1/8$ and the corresponding models, giving $A_0=1$. Distinct vertex neighborhoods have mutual separation at least $3/4$. At every stage we will use the following estimate whenever $\|F-\theta\|_\infty\le A_k\epsilon$ on its domain:
$$
H^{-1}|x-y|-\delta-2A_k\epsilon
\le |F(x)-F(y)|\le
H|x-y|+\delta+2A_k\epsilon .
$$
If $|x-y|\ge b_k$ and $\delta+2A_k\epsilon\le b_k/(2H)$, the distortion for these pairs is at most $2H$. Thus take $J_0=2H$.

Suppose the earlier map is $F_{k-1}$. For every $k$-face $\sigma$ apply 6.1 to $G_\sigma^{-1}F_{k-1}$ on $N_{b_{k-1}/2}(\partial\sigma)$. This is an allowed finite complex, extending $\sigma$ to an ambient unit cube if necessary. Its distortion is at most $HJ_{k-1}$, and its displacement at most $H(A_{k-1}+1)\epsilon$. Obtain $v_\sigma$ of distortion $\le B_k$, displacement $\le C_k\epsilon$, with agreement on $N_{\beta_k}(\partial\sigma)$ for fixed $\beta_k>0$. Decrease $\beta_k$ to at most $b_{k-1}/2$. Set
$$
b_k=\min(1/16,\beta_k/4),\qquad
F_k=G_\sigma v_\sigma\quad\text{on }N_{b_k}(\sigma).
$$
The formula is consistent. For two distinct closed lattice faces of equal dimension, a point within cube distance $a<1/4$ of both is within $a$ of both boundaries. If the varying axes differ, a varying coordinate of each is within $a$ of a fixed integer of the other, which must be an endpoint of the corresponding interval. If they agree, unequal fixed integers are impossible, so some two distinct variable intervals have a common endpoint and the point is within $a$ of it. In either case clip the remaining coordinates to the face. Hence both formulas equal the earlier map on overlaps.

For $|x-y|<b_k$, if distinct face formulas are used, each point lies within $2b_k$ of both faces and thus in the required agreement neighborhoods. The earlier map estimates apply to both points. For one face use the bound $HB_k$. Furthermore
$$
|G_\sigma v_\sigma(x)-\theta(x)|\le H C_k\epsilon+\epsilon,
$$
using the global Lipschitz bound on the model. Thus $A_k=1+HC_k$ and $J_k=\max(J_{k-1},HB_k,2H)$ suffice under the stated far-pair condition.

There is no circular choice. First run the finite recurrence for widths and upper bounds using 6.1. Next choose $\epsilon>0$ below all correction thresholds after multiplying by the indicated factors, with $2A_k\epsilon\le b_k/(4H)$ for every $k$. Then choose $\delta_0>0$ below the threshold in 6.2 for this $\epsilon,A=4\sqrt n$, and below every $b_k/(4H)$. This gives the construction for $\delta\le\delta_0$ through $\Sigma_n=E$. By (2) the resulting map is onto.

For arbitrary $\delta>0$ apply the construction to $x\mapsto\theta(ax)/a$ with $a=\delta/\delta_0$ and rescale the result by $x\mapsto aF_n(x/a)$. For $\delta=0$ use $\theta$ itself and (2). We have proved that there exist $J\ge1$ and $A\ge1$ depending only on $n,H$ such that
$$
\operatorname{bilip}P_0\le J,\qquad
\sup_x|P_0(x)-\theta(x)|\le A\delta . \tag{12}
$$

## 7. Bounded-displacement matching

Fix $n\ge2$ and $M\ge0$. Suppose two systems $(a_i),(b_i)$ with the same index type are each 1-separated and $|a_i-b_i|\le M$. We construct an ambient bi-Lipschitz homeomorphism sending each $a_i$ to $b_i$ with bound depending only on $n,M$.

For a move from $u$ to $v$ use
$$
T(x)=x+(v-u)\max(1-|x-u|/\beta,0).
$$
If $|v-u|\le\beta/4$, the perturbation has Lipschitz constant at most $1/4$. Hence $T$ is a global homeomorphism of distortion $\le2$ supported in the closed ball of radius $\beta$, fixing its boundary. It preserves the open ball by bijectivity. First choose $c_i$ from $a_i\pm e_1/20$ at distance at least $1/25$ from every $b_j$. If both choices failed, two obstacles at distance less than $1/10+2/25<1$ would have to be identical, impossible since the candidates are distance $1/10>2/25$ apart. Move $a_i$ to $c_i$ simultaneously with $\beta=1/4$. The balls are disjoint. The $c_i$ are $9/10$-separated, and all endpoints in the combined system are now mutually at least $\zeta=1/25$ apart. In particular this step covers the possibility that some original sources coincided with other targets.

Put $B=M+1$. For each index translate $c_i$ to zero. The prescribed target $q=b_i-c_i$ lies in $\overline B(0,B)$. Count the other endpoints in the ball of radius $B+1$ as obstacles. For points mutually separated by $s$ in a ball of radius $T$, their number is at most
$$
N(n,T,s)=\left\lceil(1+4\sqrt n\,T/s)^n\right\rceil
$$
by partitioning each interval $[-T,T]$ into $\lceil4\sqrt n\,T/s\rceil$ equal intervals of length $\le s/(2\sqrt n)$ with a consistent convention on endpoints. Each small box contains at most one point. Thus there are boundedly many obstacles.

With their number fixed, the configurations of $q$ and these obstacles together with the fixed origin, satisfying these closed ball and separation constraints, form a compact set. For $v\in\overline B(0,B)$ take the lesser of 1 and the minimum obstacle distance to $[0,v]\cup[v,q]$, using 1 for an empty list. This is continuous since the segments are parametrized by $[0,1]$ and moving their endpoints by at most $\eta$ moves the corresponding points by at most $\eta$. Maximizing over $v$ preserves continuity by the same uniform estimate. The maximum is positive: choose $v$ outside the finitely many lines through an endpoint and an obstacle. Each line is closed with empty interior in dimension at least two, so successive selection of smaller open balls avoids their union. Minimize over the compact configuration space and then over the finitely many nonempty sizes. We obtain $\xi>0$ independent of the index and systems. Endpoints outside the larger ball are at distance at least one from the chosen segments by convexity.

Choose $\beta=\min(1/4,\xi/4)$. Divide each of the two segments into $N_1=\max(1,\lceil 8B/\beta\rceil)$ equal steps. Each has length $\le\beta/4$. Applying the tent moves in order maps $c_i$ to $b_i$, fixes every other endpoint and is supported in the open ball about $c_i$ of radius $B+1$. Its distortion is $\le2^{2N_1}$.

Give two indices an edge if $|c_i-c_j|\le2(B+1)$. The occupied points in each integer-radius ball are finite by packing, so the index type admits an injection into the naturals. Color greedily in that order with $N_2=1+N(n,2(B+1),9/10)$ colors. At each step fewer than $N_2$ colors are forbidden. Equal-color supporting balls are disjoint. Join their maps simultaneously by 2.3(2) and compose one color after another. Each earlier or later move leaves the prescribed endpoints of the remaining and already completed indices fixed. Including the first displacement, $2^{1+2N_1N_2}$ is a valid bound $K(n,M)$. For separation $s>0$ and corresponding displacement $\le Ms$, conjugate by dilation by $s$.

## 8. The extension

Choose $\pi:E\to S$ with $|x-\pi(x)|\le R$, forcing $\pi(s)=s$ for $s\in S$. This requires only choice and relative density. For $\theta=f\pi$,
$$
H^{-1}(|x-y|-2R)\le|\theta(x)-\theta(y)|\le H(|x-y|+2R).
$$
Hence $\delta=2HR$ works in (1). Take $P_0,J,A$ from (12). The systems $a_s=P_0(s)$ and $b_s=f(s)$ are each separated by $s_0=r/\max(J,H)>0$, and
$$
|a_s-b_s|\le 2AHR\le s_0 M,\qquad M=2AH\max(J,H)D .
$$
Use Section 7 to get $J_0$ sending the first system to the second. The homeomorphism $F=J_0\circ P_0$ agrees with $f$ on every source point and has distortion at most $C=J K(n,M)$, chosen solely from $n,H,D$. This is precisely the frozen theorem. No polynomial rate is asserted.

## 9. Proof audit checklist

* **No uncontrolled interpolation.** The only spatial cutoff of a dilation has small Lipschitz perturbation. Equation (3) is an exact conjugacy computation at two specified points. The cutoff in Section 4 is applied to a smooth auxiliary field, with the regular regions checked separately.
* **No global inverse of the face map.** Every local lift uses the inverse ball at its own base point. Equation (7) compares two lifts inside one certified ball. Agreement on all shared faces precedes filling.
* **Uniformity before choice.** Scaled derivative bounds are renewed after each of finitely many operations. Thresholds in Section 5 depend only on fixed collar geometry, dimension and $L$. Section 6.3 chooses all error thresholds before the family of models. Compactness in Section 7 ranges over bounded, finite configurations with closed separation inequalities.
* **Image and boundaries.** Closeness alone is never used as a local lower Lipschitz estimate at arbitrarily small distances. Inner annuli, face collars, identity ends and the transverse boundary each have a separate close-pair argument. Global surjectivity uses the elementary ball image estimate.
* **Scope.** This is an internal mathematical check. It does not certify a Lean implementation or establish priority. The only topological input beyond elementary continuity and compactness was proved in 2.2. No external Lipschitz deformation, annulus or immersion theorem is being assumed.
