# A spectral gap on the two-sphere

[Statement](BorelEquidecomposition/Three.lean#L13) · [Lean proof](BorelEquidecomposition/SpectralGap.lean#L17) · [Energy convention](BorelEquidecomposition/AngularEnergy.lean#L22) · [Verification guide](VERIFICATION.md)

Let $\sigma$ be uniform probability on $S^2$. The assertion `SphereGap` asks for a nonempty finite set $Q$ of rotations and a constant $\kappa>0$ such that every real $f\in L^2(\sigma)$ satisfies

$$
\kappa^2 \left\|f-\int f\,d\sigma\right\|_2^2
\ \le\ \sum_{q\in Q}\|f-f\circ q\|_2^2.
$$

The [energy estimate](BorelEquidecomposition/TraceEvent.lean#L79) gives $\kappa=1/100$ for this **sum** of squared displacements. The choice of $Q$ is existential. In particular, the proof uses additional rotations beyond the six explicit generators below.

The main difficulty is to choose one finite family for infinitely many polynomial degrees. The six generators concentrate every almost invariant vector in a small subspace. A trace estimate controls its dimension. That estimate makes it possible to choose **at most four additional rotations** and rule out almost invariant vectors simultaneously in all sufficiently high degrees.

## 1. Polynomial layers and rotation averages

Write $P_D$ for the restrictions to $S^2$ of real polynomials of degree at most $D$. Lean indexes the nonconstant layers by $n\geq 0$. Set

$$
D=n+1,\qquad H_n=P_D\cap P_{D-1}^{\perp},\qquad d=\dim H_n.
$$

Use the real inner product $\langle f,h\rangle=\int fh\,d\sigma$. On continuous functions it is positive definite because every nonempty open set has positive measure. The orthogonal splitting $P_D=P_{D-1}\oplus H_n$ respects rotations. We use only $d\geq D$. In fact the $D+1$ monomials of degree $D$ in two coordinates are independent modulo $P_{D-1}$. Restrict to planes $y=bx$, average over the two signs of the remaining coordinate, and compare the leading coefficient as $b$ varies.

[Polynomial spaces](BorelEquidecomposition/HarmonicBase.lean) · [Orthogonal splitting](BorelEquidecomposition/HarmonicLayer.lean) · [Dimension bound](BorelEquidecomposition/HarmonicDimension.lean)

Let $K$ be the unit quaternions with normalized spherical measure $m$ on $S^3$. Left and right multiplication preserve $m$. Conjugating imaginary quaternions gives a rotation $\pi(g)$, and $U_g f(x)=f(\pi(g)x)$ satisfies $U_{gh}=U_h U_g$. The action is transitive. The stabilizer of each pole is transitive on every latitude about that pole.

For any orthonormal basis $v_1,\ldots,v_d$ of $H_n$ put $c_{ij}(g)=\langle U_gv_i,v_j\rangle$. The identity used twice below is

$$
\int_K c_{ij}(g)c_{k\ell}(g)\,dm(g)
=\frac{\delta_{ik}\delta_{j\ell}}{d}.
$$

To see why, compare the two kernels

$$
A(x,y)=\int_K v_i(\pi(g)x)v_k(\pi(g)y)\,dm(g),
\qquad B(x,y)=\sum_j v_j(x)v_j(y).
$$

Right invariance makes $A$ invariant under simultaneous rotations. For $f\in H_n$ the reproducing identity $\langle f,B(x,\cdot)\rangle=f(x)$ does the same for $B$. For a fixed coordinate pole $x$, both sections in $y$ belong to $H_n$ and are constant on latitudes. Such sections form a space of dimension at most one. Each is a polynomial of degree at most $D$ in the axial coordinate, and cancelling the leading term puts a linear combination in $H_n\cap P_{D-1}=\{0\}$. The reproducing section is nonzero, since otherwise transitivity would force every basis vector to vanish everywhere. Thus $A=cB$ at the pole and, by transitivity, at every $x$ with the same $c$. Comparing basis coefficients and summing the diagonal gives $dc=\delta_{ik}$.

[Spin action](BorelEquidecomposition/Spin.lean) · [Invariant probability](BorelEquidecomposition/SpinBase.lean) · [Zonal dependence](BorelEquidecomposition/HarmonicSlice.lean) · [`Frame.schur`](BorelEquidecomposition/SpinSchur.lean#L172)

## 2. A single event detects all almost invariant vectors

Take the six unit quaternions

$$
S=\{(1\pm2\mathbf i)/\sqrt5,\ (1\pm2\mathbf j)/\sqrt5,\ (1\pm2\mathbf k)/\sqrt5\}.
$$

They occur in inverse pairs, so $T=\frac{1}{6}\sum_{s\in S}U_s$ is self-adjoint. Choose an orthonormal eigenbasis on $H_n$ with eigenvalues $t_i$. Write $I=\{i:t_i\geq0.99\}$ and $R=|I|$.

Suppose $0\ne f\in H_n$ satisfies $\|f-U_s f\|_2^2\leq10^{-4}\|f\|_2^2$ for every $s\in S$. The identity $\langle (1-T)f,f\rangle=\frac{1}{12}\sum_s\|f-U_s f\|_2^2$ bounds the energy outside $I$. The projection $u$ onto the indicated eigenspaces retains at least $0.99\|f\|_2^2$ of squared norm.

If the same displacement bound holds for $g\in K$, replacing $f$ by $u$ in the correlation leaves $\langle U_g u,u\rangle\geq\|f\|_2^2/2$. By Cauchy–Schwarz the squared correlation is bounded by $\|u\|_2^4\sum_{i,j\in I} c_{ij}(g)^2$. Since $\|u\|_2\leq\|f\|_2$, this puts $g$ in

$$
E_n=\left\{g:\ \sum_{i,j\in I}c_{ij}(g)^2\geq\frac{1}{4}\right\}.
$$

The key point in [`high_event`](BorelEquidecomposition/SpinEigenBound.lean#L156) is that **$E_n$ depends on the layer and its eigenbasis alone**. A point outside $E_n$ rules out every such $f$ at once. By Schur orthogonality the integral of the block sum is $R^2/d$. [Markov's inequality](BorelEquidecomposition/TraceEvent.lean#L38) gives $m(E_n)\leq4R^2/d$. To use this bound we need control of $R$.

[Rotation operators](BorelEquidecomposition/Action.lean) · [Eigenbasis](BorelEquidecomposition/SpinEigen.lean)

## 3. Why the high eigenspace has small rank

Assume $R>0$ and form the normalized trace $F(g)=R^{-1}\sum_{i\in I}c_{ii}(g)$. We have $|F|\leq1$ and, again by orthogonality,

$$
\int_K F^2\,dm=\frac{1}{Rd}\leq\frac{1}{RD}.
$$

We obtain a lower bound on the same integral by finding many separated points of large correlation.

**Reduced words.** Form the shell of words of length $L\geq1$ in $S$ by forbidding adjacent inverse letters. It contains $6\cdot 5^{L-1}$ elements of $K$, separated by at least $5^{-L/2}$ in the ambient Euclidean metric. Removing the common normalization $5^{-L/2}$ leaves integral quaternions. For a product nonzero modulo five, at most one unnormalized generator can annihilate it on the left modulo five, since the difference of two generators has squared norm eight or sixteen. The inverse letter does annihilate the product, so a reduced extension preserves nonvanishing. Induction recovers the first letter, then the remaining word. The difference of distinct integral products has norm at least one.

For a unit eigenvector with eigenvalue $t\geq0.99$, let $a_L$ be its mean diagonal coefficient over the shell. Counting extensions and cancellations gives

$$
a_0=1,\qquad a_1=t,\qquad 6t a_{L+1}=5a_{L+2}+a_L.
$$

Induction gives $a_{L+1}\geq0.98a_L$ and hence $a_L\geq0.98^L$. Averaging over the high eigenvectors gives the same lower bound for the shell mean of $F$.

[Integral words](BorelEquidecomposition/FreeWords.lean) · [Shell recurrence](BorelEquidecomposition/FreeShell.lean) · [Trace estimates](BorelEquidecomposition/TraceRank.lean)

**From points to balls.** Each diagonal coefficient is $20D$-Lipschitz. On a quaternion circle $g=t+su$ with $u$ a unit imaginary quaternion and $t^2+s^2=1$, the coefficient has the form $p(t)+s q(t)$ with degrees at most $4D+4$. Here the coordinates of $\pi(g)x$ are quadratic in $t,s$, and $s^2=1-t^2$ removes every higher power of $s$. Averaging over the two signs of $s$ gives $|p|\leq1$ on $[-1,1]$. Writing $F_i(g)=c_{ii}(g)$, the inequality $F_i(t+su)\geq2p(t)-1$ follows by applying the upper bound to $t-su$. A Chebyshev endpoint estimate for $p$ and $\operatorname{dist}(g,1)^2=2(1-t)$ bound the correlation deficit quadratically in distance. Taking a square root bounds the displacement of the unit vector, which in turn gives the Lipschitz estimate for the coefficient and for $F$.

There is a uniform $b>0$ with $m(B(x,r))\geq br^3$ for $0<r\leq1$. The cone $C$ over the cap, with radial parameter in $(0,1)$, contains both $(1-r/2)C$ and the ambient four-ball of radius $r/8$ about $(1-r/4)x$. They are disjoint. Thus $[1-(1-r/2)^4]\operatorname{vol}_4(C)$ dominates a constant times $r^4$. The bracket is at most $2r$, giving the cubic power required for the cap.

[Circle restrictions](BorelEquidecomposition/ArcPolynomial.lean) · [Lipschitz estimate](BorelEquidecomposition/TraceLip.lean) · [Cap volumes](BorelEquidecomposition/SpinVolume.lean#L115)

**Packing.** Choose $j=\lfloor\log_5 D\rfloor+1$, $M=5^j$, $L=2j$ and $a=0.98^{2j}$. Then $D\leq M\leq5D$. At least $M^2a/2$ shell points have $F\geq a/2$, since the shell mean is at least $a$ and $F\leq1$. Balls of radius $a/(100M)$ about these points are disjoint, and $F\geq a/4$ on each. Consequently

$$
\frac{M^2 a}{2}\,b\left(\frac{a}{100M}\right)^3
\left(\frac{a}{4}\right)^2
\leq \frac{1}{RD}.
$$

This bounds $Ra^6$ uniformly. Since $a^{24}M=(5\cdot0.98^{48})^j\geq1$, taking fourth powers gives **$R^4\leq C D$** for a fixed $C$. The case $R=0$ is immediate.

[`rank_bound`](BorelEquidecomposition/TracePacking.lean#L97) · [`Frame.rank_high`](BorelEquidecomposition/TraceRank.lean#L110)

## 4. One finite family for every degree

[Combining the event and rank estimates](BorelEquidecomposition/TraceEvent.lean#L50) gives

$$
m(E_n)^4\leq 4^4 R^8/d^4\leq 4^4 C^2/(n+1)^2.
$$

Choose four independent points of $K$ once. The probability that all four belong to $E_n$ is $m(E_n)^4$, summable over $n$. By Borel–Cantelli there exists a fixed choice for which, beyond some $N$, at least one of the four lies outside $E_n$ on every layer. No independence across degrees is needed. The six generators and these four choices give [one family for all high degrees](BorelEquidecomposition/TraceEvent.lean#L65).

For each remaining layer the Haar mean of $\langle U_g f,f\rangle$ is zero by transitivity and orthogonality to constants. Thus for every nonzero $f$ some $g$ gives $\|f-U_g f\|_2^2>\|f\|_2^2$. Strict inequality defines an open condition on the finite-dimensional unit sphere. A finite subcover supplies finitely many rotations per low layer.

Taking the union gives a single family. Each layer contributes orthogonally to both the centered norm and the sum of squared displacements. Summing first on polynomial restrictions and then using density and continuity in $L^2(\sigma)$ gives the stated energy estimate. [Adding the identity](BorelEquidecomposition/SpectralGap.lean#L17) gives a nonempty family without changing the energy. The argument supplies no numerical bound on the cutoff $N$ or on the total number of low-degree rotations.

[Four-point avoidance](BorelEquidecomposition/SpinAvoid.lean#L23) · [Low layers](BorelEquidecomposition/HarmonicLow.lean#L106) · [Joining the families](BorelEquidecomposition/Harmonic.lean) · [Passage to $L^2$](BorelEquidecomposition/HarmonicEnergy.lean#L171)

## Where the gap enters the proof

Applying the estimate to [indicators of measurable sets](BorelEquidecomposition/AngularEnergy.lean#L71) controls the mass moved between a set and its complement by the rotations. [Integration over level sets and spherical smoothing](BorelEquidecomposition/AngularTV.lean#L200) then give the corresponding displacement estimate in total variation, including singular probabilities. In the [three-dimensional argument](BorelEquidecomposition/SpectralGap.lean#L27), this supplies angular control for both the displacement of singular measures and expansion on a shell.
