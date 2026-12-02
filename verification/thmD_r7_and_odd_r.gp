\\ Theorem D (odd r >= 7, partial record): the r = 7 identity and the general lemma R + r y R' = (y-1)^(r-1).
A=3828*y^6-27434*y^5+85140*y^4-149640*y^3+164604*y^2-123453*y+164604;
R7=sum(j=0,6,binomial(6,j)*(-y)^j/(7*j+1));
print("A == 164604*R and A(1) == 7^6: ", A==164604*R7, " ", subst(A,y,1)==7^6);
num=y*A^7-7^42; [V,rem]=divrem(num,(y-1)^7);
print("(y-1)^7 divides y A^7 - 7^42: ", rem==0, "  deg V = ", poldegree(V), "  V integral: ", denominator(content(V))==1, "  V(0) == 7^42: ", subst(V,y,0)==7^42);
print("V squarefree: ", poldegree(gcd(V,deriv(V)))==0);
print("A + 7yA' == 164604 (y-1)^6: ", A+7*y*deriv(A)==164604*(y-1)^6);
print("sum of |coefficients| of A = ", vecsum(abs(Vec(A))), "   exponent (7*301-1)/(6*301) = ", (7*301-1)/(6*301));
{forstep(r=3,31,2, my(R=sum(j=0,r-1, binomial(r-1,j)*(-y)^j/(r*j+1)));
  if(R + r*y*deriv(R) != (y-1)^(r-1) || poldegree(gcd(R,deriv(R)))>0, print("FAIL r=",r)));
 print("general lemma R + r y R' = (y-1)^(r-1), R squarefree: checked for odd r <= 31");}
